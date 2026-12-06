import random
import sys
import dns.name

from common import run_cli_stdin, to_hex


def encode_label(label: bytes) -> bytes:
    return bytes([len(label)]) + label


def encode_name(labels: list[bytes]) -> bytes:
    return b"".join(encode_label(l) for l in labels) + b"\x00"


def encode_ptr(target: int) -> bytes:
    return bytes([0xC0 | (target >> 8), target & 0xFF])


def rand_label(rng: random.Random, min_len: int = 1, max_len: int = 15) -> bytes:
    n = rng.randint(min_len, max_len)
    alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789-._ \\"
    return bytes(rng.choice(alphabet) for _ in range(n))


def rand_name(rng: random.Random, min_labels: int = 0, max_labels: int = 5) -> list[bytes]:
    k = rng.randint(min_labels, max_labels)
    labels = [rand_label(rng) for _ in range(k)]
    while sum(1 + len(l) for l in labels) + 1 > 255:
        labels.pop()
    return labels


def make_cases(seed: int = 20260401) -> list[tuple[str, bytes, int, str, bool]]:
    """Return list of (category, packet, offset, expected_line, is_policy)."""
    rng = random.Random(seed)
    cases: list[tuple[str, bytes, int, str, bool]] = []

    # 1. valid uncompressed names (with random prefix and suffix)
    for _ in range(1000):
        labels = rand_name(rng, 0, 6)
        pre = rng.randbytes(rng.randint(0, 32))
        suf = rng.randbytes(rng.randint(0, 16))
        wire = encode_name(labels)
        pkt = pre + wire + suf
        off = len(pre)
        expected = f"OK {len(wire)} {dns.name.Name(labels + [b'']).to_text()}"
        cases.append(("valid", pkt, off, expected, False))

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
        cases.append(("backward_ptr", pkt, off, expected, False))

    # 3. chained pointers (2 or 3 hops strictly decreasing)
    for _ in range(700):
        depth = rng.randint(2, 4)
        all_labels: list[bytes] = []
        buf = bytearray(rng.randbytes(rng.randint(0, 12)))
        cur_ptr_target = None
        last_len = 0
        for hop in range(depth):
            seg = rand_name(rng, 1 if hop == 0 else 0, 2)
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
            buf.extend(rng.randbytes(rng.randint(0, 8)))
        assert cur_ptr_target is not None
        expected = f"OK {last_len} {dns.name.Name(all_labels + [b'']).to_text()}"
        cases.append(("chained_ptr", bytes(buf), cur_ptr_target, expected, False))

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
        cases.append(("truncated", pkt, off, "ERR", False))

    # 5. out-of-range pointer (offset >= len(pkt) or target >= len(pkt))
    for _ in range(400):
        if rng.randint(0, 1) == 0:
            pkt = encode_name([b"a"])
            off = len(pkt) + rng.randint(0, 10)
        else:
            pkt = b"\x01a\x00" + encode_ptr(50)
            off = 3
        cases.append(("oob_ptr", pkt, off, "ERR", False))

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
        cases.append(("cyclic_ptr", pkt, off, "ERR", False))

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
        cases.append(("policy", pkt, off, "ERR", True))

    # 8. reserved label types (0x40..0xBF)
    for _ in range(300):
        tag = rng.choice([0x40, 0x7F, 0x80, 0xBF])
        pkt = bytes([tag]) + b"\x01a\x00"
        cases.append(("reserved_type", pkt, 0, "ERR", False))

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
        cases.append(("overlong", pkt, off, "ERR", False))

    return cases


def dnspython_decode(pkt: bytes, off: int) -> str:
    try:
        name, consumed = dns.name.from_wire(pkt, off)
        return f"OK {consumed} {name.to_text()}"
    except Exception:
        return "ERR"


def main() -> int:
    cases = make_cases()
    stdin_lines = "\n".join(f"{off} {to_hex(pkt)}" for _, pkt, off, _, _ in cases) + "\n"
    out_lines = run_cli_stdin(["decode", "--stdin"], stdin_lines).splitlines()

    if len(out_lines) != len(cases):
        print(f"UNEXPECTED line count mismatch: got {len(out_lines)}, expected {len(cases)}")
        return 1

    counts: dict[str, int] = {}
    unexpected = 0
    for (cat, pkt, off, expected, is_policy), actual in zip(cases, out_lines):
        counts[cat] = counts.get(cat, 0) + 1
        if actual != expected:
            print(f"UNEXPECTED [{cat}] off={off}: got {actual!r}, expected {expected!r}")
            unexpected += 1
            continue

        dns_res = dnspython_decode(pkt, off)
        if is_policy:
            # Our policy rejects forward pointers and same-run pointers (ERR),
            # even when dnspython accepts them (OK).
            if actual != "ERR":
                print(f"UNEXPECTED [policy] off={off}: expected ERR, got {actual!r}")
                unexpected += 1
        else:
            if actual != dns_res:
                print(f"UNEXPECTED [{cat}] vs dnspython off={off}: ours={actual!r}, dnspython={dns_res!r}")
                unexpected += 1

    print(f"Total cases: {len(cases)}")
    for cat, n in sorted(counts.items()):
        print(f"  {cat}: {n}")
    print(f"UNEXPECTED disagreements: {unexpected}")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
