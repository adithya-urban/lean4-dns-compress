import random
import subprocess
import sys
import dns.name

from common import ROOT, find_binary, run_cli_stdin, to_hex


def encode_label(label: bytes) -> bytes:
    return bytes([len(label)]) + label


def encode_name(labels: list[bytes]) -> bytes:
    return b"".join(encode_label(l) for l in labels) + b"\x00"


def encode_ptr(target: int) -> bytes:
    return bytes([0xC0 | (target >> 8), target & 0xFF])


def rand_label(rng: random.Random, min_len: int = 1, max_len: int = 15) -> bytes:
    n = rng.randint(min_len, max_len)
    alphabet = b'abcdefghijklmnopqrstuvwxyz0123456789-._ \\"();@$'
    return bytes(rng.choice(alphabet) for _ in range(n))


def rand_name(rng: random.Random, min_labels: int = 0, max_labels: int = 5) -> list[bytes]:
    k = rng.randint(min_labels, max_labels)
    labels = [rand_label(rng) for _ in range(k)]
    while sum(1 + len(l) for l in labels) + 1 > 255:
        labels.pop()
    return labels


def make_cases(seed: int = 20260401) -> list[tuple[str, bytes, int, str, int | None, str]]:
    """Return list of (category, packet, offset, expected_line, expected_consumed, mode).

    mode is one of:
      - "match": ours and dnspython must both match expected_line
      - "policy_err": ours must be ERR (forward/same-run pointer rejected by t < start)
      - "deep_chain": >16 hops; ours must match expected_line (OK), dnspython may return ERR
    """
    rng = random.Random(seed)
    cases: list[tuple[str, bytes, int, str, int | None, str]] = []

    # 1. valid uncompressed names (with random prefix and suffix)
    for _ in range(1000):
        labels = rand_name(rng, 0, 6)
        pre = rng.randbytes(rng.randint(0, 32))
        suf = rng.randbytes(rng.randint(0, 16))
        wire = encode_name(labels)
        pkt = pre + wire + suf
        off = len(pre)
        expected = f"OK {len(wire)} {dns.name.Name(labels + [b'']).to_text()}"
        cases.append(("valid", pkt, off, expected, len(wire), "match"))

    # 2. valid with a backward pointer to an earlier suffix
    for _ in range(1000):
        suffix = rand_name(rng, 1, 4)
        prefix_labels = rand_name(rng, 0, 3)
        while sum(1 + len(l) for l in prefix_labels + suffix) + 1 > 255:
            prefix_labels.pop()
        pad1 = rng.randbytes(rng.randint(0, 20))
        suf_off = len(pad1)
        pad2 = rng.randbytes(rng.randint(0, 20))
        pkt = pad1 + encode_name(suffix) + pad2
        off = len(pkt)
        head = b"".join(encode_label(l) for l in prefix_labels) + encode_ptr(suf_off)
        pkt = pkt + head + rng.randbytes(rng.randint(0, 10))
        expected = f"OK {len(head)} {dns.name.Name(prefix_labels + suffix + [b'']).to_text()}"
        cases.append(("backward_ptr", pkt, off, expected, len(head), "match"))

    # 3a. chained pointers covering 1..16 hops (strictly decreasing, within dnspython's 16-hop cap)
    def make_chained_case(cat: str, depth: int, mode: str) -> None:
        all_labels: list[bytes] = []
        buf = bytearray(rng.randbytes(rng.randint(0, 12)))
        cur_ptr_target = None
        last_len = 0
        for hop in range(depth):
            seg = rand_name(rng, 1 if hop == 0 else 0, 1 if depth > 10 else 2)
            while sum(1 + len(l) for l in seg + all_labels) + 1 > 255:
                seg = seg[:-1] if seg else []
            all_labels = seg + all_labels
            off = len(buf)
            if cur_ptr_target is None:
                chunk = encode_name(seg)
            else:
                chunk = b"".join(encode_label(l) for l in seg) + encode_ptr(cur_ptr_target)
            buf.extend(chunk)
            cur_ptr_target = off
            last_len = len(chunk)
            buf.extend(rng.randbytes(rng.randint(0, 4)))
        assert cur_ptr_target is not None
        expected = f"OK {last_len} {dns.name.Name(all_labels + [b'']).to_text()}"
        cases.append((cat, bytes(buf), cur_ptr_target, expected, last_len, mode))

    for i in range(480):
        make_chained_case("chained_ptr", (i % 16) + 1, "match")

    # 3b. deep chained pointers covering 17..40 hops (dnspython raises PointerChainTooLong; ours must be OK)
    for i in range(480):
        make_chained_case("deep_chained_ptr", (i % 24) + 17, "deep_chain")

    # 3c. valid policy-boundary cases (t = start - 1; must be OK on both sides)
    for i in range(200):
        pre = rng.randbytes(rng.randint(0, 24))
        t = len(pre)
        start = t + 1
        if i % 2 == 0:
            prefix_labels = rand_name(rng, 1, 3)
            head = b"".join(encode_label(l) for l in prefix_labels) + encode_ptr(t)
            pkt = pre + b"\x00" + head + rng.randbytes(rng.randint(0, 8))
            expected = f"OK {len(head)} {dns.name.Name(prefix_labels + [b'']).to_text()}"
            cases.append(("policy_boundary", pkt, start, expected, len(head), "match"))
        else:
            # Bare pointer directly at start = t + 1 pointing to root at t = start - 1
            pkt = pre + b"\x00" + encode_ptr(t) + rng.randbytes(rng.randint(0, 8))
            expected = "OK 2 ."
            cases.append(("policy_boundary", pkt, start, expected, 2, "match"))

    # 4. truncated (mid-label, missing terminator, or missing pointer 2nd byte)
    for _ in range(500):
        kind = rng.randint(0, 2)
        if kind == 0:
            pkt = b"\x05abc"
            off = 0
        elif kind == 1:
            pkt = encode_label(b"abc")
            off = 0
        else:
            pkt = b"\x01a\xc0"
            off = 0
        cases.append(("truncated", pkt, off, "ERR", None, "match"))

    # 5. out-of-range pointer (offset >= len(pkt) or target >= len(pkt))
    for _ in range(400):
        if rng.randint(0, 1) == 0:
            pkt = encode_name([b"a"])
            off = len(pkt) + rng.randint(0, 10)
        else:
            pkt = b"\x01a\x00" + encode_ptr(50)
            off = 3
        cases.append(("oob_ptr", pkt, off, "ERR", None, "match"))

    # 6. self or cyclic pointer
    for _ in range(400):
        kind = rng.randint(0, 2)
        if kind == 0:
            pkt = encode_ptr(0)
            off = 0
        elif kind == 1:
            pkt = encode_ptr(2) + encode_ptr(0)
            off = 0
        else:
            pkt = b"\x01a" + encode_ptr(0)
            off = 0
        cases.append(("cyclic_ptr", pkt, off, "ERR", None, "match"))

    # 7. forward pointer and same-run pointer (policy)
    for _ in range(400):
        kind = rng.randint(0, 2)
        if kind == 0:
            # Forward pointer to valid name later in buffer
            pkt = encode_ptr(2) + encode_name([b"ok"])
            off = 0
        elif kind == 1:
            # Label followed by forward pointer
            pkt = encode_label(b"a") + encode_ptr(4) + encode_name([b"b"])
            off = 0
        else:
            # Pointer into same label run: label payload contains "\x01x\x00",
            # followed by a pointer to offset 1 (which is >= start=0, < p=5).
            pkt = b"\x03\x01x\x00\xc0\x01"
            off = 0
        cases.append(("policy", pkt, off, "ERR", None, "policy_err"))

    # 8. reserved label types (0x40..0xBF)
    for _ in range(300):
        tag = rng.choice([0x40, 0x7F, 0x80, 0xBF])
        pkt = bytes([tag]) + b"\x01a\x00"
        cases.append(("reserved_type", pkt, 0, "ERR", None, "match"))

    # 9. over-long (> 255 wire bytes, direct or via pointer)
    for _ in range(300):
        if rng.randint(0, 1) == 0:
            labels = [b"a" * 63] * 4
            pkt = encode_name(labels)
            off = 0
        else:
            # 3*64 + 62 + 1 = 255 at offset 0, then 1-byte label + ptr at 255 -> 257
            base = b"".join(encode_label(b"a" * 63) for _ in range(3)) + encode_label(b"b" * 61) + b"\x00"
            off = len(base)
            pkt = base + encode_label(b"c") + encode_ptr(0)
        cases.append(("overlong", pkt, off, "ERR", None, "match"))

    # 10. pointer target overlapping caller's start offset (must be ERR on both ours and dnspython)
    for pad_len in range(1, 51):
        # Target at 0 has a label whose payload crosses `off`, followed by a valid root at the end.
        target_len = pad_len + 5
        pkt = bytes([target_len]) + (b"x" * pad_len) + b"\x01a" + encode_ptr(0) + b"\x00"
        off = pad_len + 1
        cases.append(("pointer_overlap", pkt, off, "ERR", None, "match"))
        # Multi-hop variant: off -> t1 -> t2 where t1's label run crosses off
        pkt2 = b"\x01z\x00" + bytes([pad_len + 4]) + (b"y" * pad_len) + encode_ptr(0) + encode_ptr(3) + b"\x00"
        off2 = 3 + 1 + pad_len + 2
        cases.append(("pointer_overlap", pkt2, off2, "ERR", None, "match"))

    return cases


def dnspython_decode(pkt: bytes, off: int) -> str:
    try:
        name, consumed = dns.name.from_wire(pkt, off)
        return f"OK {consumed} {name.to_text()}"
    except Exception:
        return "ERR"


def test_of_text(rng: random.Random) -> int:
    """Compare Name.ofText? (`encode` CLI) against dns.name.from_text on valid, invalid, relative, and non-ASCII names."""
    samples: list[tuple[str, str]] = [
        ("root", "."),
        ("simple", "a."),
        ("fqdn", "www.example.com."),
        ("escaped_dot", r"a\.b.c."),
        ("escaped_specials", r"\@\$\(\)\;\"\\\.."),
        ("escaped_space", r"a\ b.example."),
        ("dec_escapes", r"\000.\032.\127.\128.\255."),
        ("max_255", ".".join(["a" * 63, "b" * 63, "c" * 63, "d" * 61]) + "."),
        ("max_127_labels", ".".join(["a"] * 127) + "."),
        ("invalid_128_labels", ".".join(["a"] * 128) + "."),
        ("invalid_empty", ""),
        ("invalid_dots", ".."),
        ("invalid_empty_label", "a..b."),
        ("invalid_leading_dot", ".a."),
        ("invalid_dec_256", r"\256."),
        ("invalid_dec_999", r"\999."),
        ("invalid_dec_1digit", r"\0."),
        ("invalid_dec_2digit", r"\00."),
        ("invalid_dec_alpha", r"\0a."),
        ("invalid_trailing_backslash", "a\\"),
        ("invalid_label_64", "a" * 64 + "."),
        ("invalid_over_255", ".".join(["a" * 63] * 4) + "."),
        ("invalid_oversized_600", "a" * 600 + "."),
        ("invalid_oversized_1100", ".".join(["a"] * 550) + "."),
        ("relative_single", "a"),
        ("relative_fqdn", "www.example.com"),
        ("relative_escaped_dot", r"a\."),
        ("relative_dec_dot", r"\046"),
        ("relative_multi", r"a\.b.c"),
        ("escaped_dot_absolute", r"\.."),
    ]
    for b in range(256):
        samples.append(("dec_all_256", f"\\{b:03d}."))
    for _ in range(30):
        labels = rand_name(rng, 1, 4)
        samples.append(("random_valid", dns.name.Name(labels + [b""]).to_text()))
    for _ in range(10):
        raw_bytes = bytes(rng.randint(0, 255) for _ in range(rng.randint(1, 10)))
        samples.append(("random_binary_label", dns.name.Name([raw_bytes, b""]).to_text()))

    bin_cmd = find_binary()
    unexpected = 0
    for cat, text in samples:
        proc = subprocess.run(
            bin_cmd + ["encode", text],
            capture_output=True,
            text=True,
            cwd=ROOT,
            check=False,
        )
        ours = f"OK {proc.stdout.strip()}" if proc.returncode == 0 else "ERR"
        try:
            dns_wire = dns.name.from_text(text, origin=None).to_wire().hex()
            dns_res = f"OK {dns_wire}"
        except Exception:
            dns_res = "ERR"

        if ours != dns_res:
            print(f"UNEXPECTED [ofText?/{cat}] {text!r}: ours={ours!r}, dnspython={dns_res!r}")
            unexpected += 1

    # ASCII-only boundary vs dnspython IDNA: non-ASCII UTF-8 must be rejected cleanly by `encode`
    for non_ascii in ("café.", "bücher.example."):
        proc = subprocess.run(
            bin_cmd + ["encode", non_ascii],
            capture_output=True,
            text=True,
            encoding="utf-8",
            cwd=ROOT,
            check=False,
        )
        if proc.returncode != 1 or proc.stdout.strip() != "ERR":
            print(f"UNEXPECTED [ofText?/non_ascii] {non_ascii!r}: rc={proc.returncode}, out={proc.stdout!r}")
            unexpected += 1

    print(f"ofText? cases: {len(samples) + 2}, unexpected: {unexpected}")
    return unexpected


def test_to_text_256() -> int:
    """Compare Name.toText escaping against dnspython on all 256 single-byte labels and special ASCII octets."""
    pkts: list[tuple[str, bytes]] = []
    for b in range(256):
        pkts.append((f"byte_{b:02x}", bytes([1, b, 0])))
    special = bytes([0x22, 0x24, 0x28, 0x29, 0x2E, 0x3B, 0x40, 0x5C, 0x20, 0x00, 0x7F, 0x80, 0xFF])
    pkts.append(("all_specials", bytes([len(special)]) + special + b"\x00"))

    stdin_lines = "\n".join(f"0 {to_hex(pkt)}" for _, pkt in pkts) + "\n"
    out_lines = run_cli_stdin(["decode", "--stdin"], stdin_lines).splitlines()
    if len(out_lines) != len(pkts):
        print(f"UNEXPECTED [toText_256] line count: {len(out_lines)} != {len(pkts)}")
        return 1

    unexpected = 0
    for (tag, pkt), actual in zip(pkts, out_lines):
        dns_res = dnspython_decode(pkt, 0)
        if actual != dns_res:
            print(f"UNEXPECTED [toText_256/{tag}]: ours={actual!r}, dnspython={dns_res!r}")
            unexpected += 1
    print(f"toText 256-byte cases: {len(pkts)}, unexpected: {unexpected}")
    return unexpected


def test_single_shot_decode_cli() -> int:
    """Verify single-shot `decode`, `--help`, exit codes, CRLF, blank lines, and invalid UTF-8 stdin handling."""
    bin_cmd = find_binary()
    cli_cases: list[tuple[str, list[str], int, str]] = [
        ("root", ["decode", "0", "00"], 0, "OK 1 ."),
        ("fqdn", ["decode", "0", "03777777076578616d706c6503636f6d00"], 0, "OK 17 www.example.com."),
        ("offset_ptr", ["decode", "3", "016100026263c000"], 0, "OK 5 bc.a."),
        ("policy_boundary", ["decode", "1", "00c000"], 0, "OK 2 ."),
        ("forward_ptr", ["decode", "0", "c00200"], 1, "ERR"),
        ("overlap_ptr", ["decode", "17", "0f" + "41" * 15 + "0503616263c000"], 1, "ERR"),
        ("oob_off", ["decode", "5", "00"], 1, "ERR"),
        ("truncated", ["decode", "0", "036162"], 1, "ERR"),
        ("bad_offset", ["decode", "abc", "00"], 1, "ERR"),
        ("underscore_offset", ["decode", "1_0", "00"], 1, "ERR"),
        ("plus_offset", ["decode", "+0", "00"], 1, "ERR"),
        ("neg_offset", ["decode", "-1", "00"], 1, "ERR"),
        ("upper_hex", ["decode", "0", "01AA00"], 0, r"OK 3 \170."),
        ("bad_hex", ["decode", "0", "zz"], 1, "ERR"),
        ("odd_hex", ["decode", "0", "0"], 1, "ERR"),
        ("missing_arg", ["decode", "0"], 1, "ERR"),
        ("help", ["--help"], 0, "usage:"),
    ]
    unexpected = 0
    for tag, args, exp_rc, exp_out in cli_cases:
        proc = subprocess.run(bin_cmd + args, capture_output=True, text=True, cwd=ROOT, check=False)
        out = proc.stdout.strip()
        ok = (proc.returncode == exp_rc) and (
            out.startswith(exp_out) if exp_out == "usage:" else out == exp_out
        )
        if not ok:
            print(f"UNEXPECTED [single_shot/{tag}] args={args}: rc={proc.returncode}, out={out!r}")
            unexpected += 1

    stdin_regressions: list[tuple[str, bytes, list[str]]] = [
        ("crlf", b"0 00\r\n3 0161000162C000\r\n", ["OK 1 .", "OK 4 b.a."]),
        ("blank_and_ws_lines", b"\n\r\n   \n 0 00 \n0 00", ["ERR", "ERR", "ERR", "ERR", "OK 1 ."]),
        ("empty_stdin", b"", []),
        ("invalid_utf8_stdin", b"\xff\xfe\n0 00\n", ["ERR", "OK 1 ."]),
    ]
    for tag, payload, exp_lines in stdin_regressions:
        proc = subprocess.run(
            bin_cmd + ["decode", "--stdin"],
            input=payload,
            capture_output=True,
            cwd=ROOT,
            check=False,
        )
        got_lines = proc.stdout.decode("utf-8").splitlines()
        if proc.returncode != 0 or proc.stderr != b"" or got_lines != exp_lines:
            print(
                f"UNEXPECTED [stdin/{tag}]: rc={proc.returncode}, "
                f"err={proc.stderr!r}, lines={got_lines!r}, expected={exp_lines!r}"
            )
            unexpected += 1
    print(f"Single-shot CLI cases: {len(cli_cases) + len(stdin_regressions)}, unexpected: {unexpected}")
    return unexpected


REQUIRED_MIN_COUNTS = {
    "valid": 500,
    "backward_ptr": 500,
    "chained_ptr": 300,
    "deep_chained_ptr": 200,
    "policy_boundary": 100,
    "truncated": 200,
    "oob_ptr": 200,
    "cyclic_ptr": 200,
    "policy": 200,
    "reserved_type": 200,
    "overlong": 200,
    "pointer_overlap": 10,
}


def main() -> int:
    cases = make_cases()
    stdin_lines = "\n".join(f"{off} {to_hex(pkt)}" for _, pkt, off, _, _, _ in cases) + "\n"
    out_lines = run_cli_stdin(["decode", "--stdin"], stdin_lines).splitlines()

    if len(out_lines) != len(cases):
        print(f"UNEXPECTED line count mismatch: got {len(out_lines)}, expected {len(cases)}")
        return 1

    counts: dict[str, int] = {}
    ok_count = 0
    err_count = 0
    nonzero_off_ok = 0
    dns_checked = 0
    unexpected = 0
    for (cat, pkt, off, expected, exp_consumed, mode), actual in zip(cases, out_lines):
        counts[cat] = counts.get(cat, 0) + 1
        if actual != expected:
            print(f"UNEXPECTED [{cat}] off={off}: got {actual!r}, expected {expected!r}")
            unexpected += 1
            continue

        if actual.startswith("OK "):
            ok_count += 1
            parts = actual.split(" ", 2)
            assert len(parts) == 3, f"Malformed OK output: {actual!r}"
            got_consumed = int(parts[1])
            assert exp_consumed is not None and got_consumed == exp_consumed, (
                f"[{cat}] off={off}: consumed={got_consumed}, expected={exp_consumed}"
            )
            if off > 0:
                assert got_consumed != exp_consumed + off, (
                    f"[{cat}] off={off}: consumed {got_consumed} looks like endOff instead of endOff - off"
                )
                nonzero_off_ok += 1
        else:
            err_count += 1

        dns_res = dnspython_decode(pkt, off)
        dns_checked += 1
        if mode == "policy_err":
            # Our strict `t < start` policy rejects forward and same-run pointers (ERR),
            # stricter than RFC 1035 wording (dnspython also rejects these with BadPointer).
            if actual != "ERR" or dns_res != "ERR":
                print(f"UNEXPECTED [policy] off={off}: ours={actual!r}, dnspython={dns_res!r}")
                unexpected += 1
        elif mode == "deep_chain":
            # Chains > 16 hops exceed dnspython's PointerChainTooLong cap, so dnspython=ERR is allowed;
            # ours must still decode to the expected OK result.
            if not actual.startswith("OK ") or dns_res not in (expected, "ERR"):
                print(f"UNEXPECTED [{cat}] off={off}: ours={actual!r}, dnspython={dns_res!r}")
                unexpected += 1
        else:
            if actual != dns_res:
                print(f"UNEXPECTED [{cat}] vs dnspython off={off}: ours={actual!r}, dnspython={dns_res!r}")
                unexpected += 1

    if dns_checked != len(cases):
        print(f"UNEXPECTED: dnspython check ran on {dns_checked} != {len(cases)} cases")
        unexpected += 1

    for req_cat, min_n in REQUIRED_MIN_COUNTS.items():
        if counts.get(req_cat, 0) < min_n:
            print(f"UNEXPECTED: category {req_cat!r} has {counts.get(req_cat, 0)} cases (< {min_n})")
            unexpected += 1
    if ok_count == 0 or err_count == 0 or nonzero_off_ok < 500:
        print(f"UNEXPECTED coverage: ok={ok_count}, err={err_count}, nonzero_off_ok={nonzero_off_ok}")
        unexpected += 1

    unexpected += test_of_text(random.Random(20260403))
    unexpected += test_to_text_256()
    unexpected += test_single_shot_decode_cli()

    print(f"Total cases: {len(cases)}")
    for cat, n in sorted(counts.items()):
        print(f"  {cat}: {n}")
    print(f"UNEXPECTED disagreements: {unexpected}")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
