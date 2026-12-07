import random
import sys
import time
import dns.message
import dns.name
import dns.rrset

from common import run_cli_stdin, to_hex


def rand_suffix(rng: random.Random) -> list[str]:
    tlds = ["com", "org", "net", "arpa"]
    mids = ["example", "test", "lab", "corp", "isi"]
    return [rng.choice(mids), rng.choice(tlds)]


def rand_owner(rng: random.Random, suffixes: list[list[str]]) -> dns.name.Name:
    suf = rng.choice(suffixes)
    k = rng.randint(0, 3)
    subs = [f"h{rng.randint(0, 12)}" for _ in range(k)]
    return dns.name.from_text(".".join(subs + suf) + ".")


def make_rdata_list(rng: random.Random, rdtype: str, suffixes: list[list[str]]) -> list[str]:
    count = rng.randint(1, 2)
    out: list[str] = []
    for _ in range(count):
        if rdtype == "A":
            out.append(f"192.0.2.{rng.randint(1, 250)}")
        elif rdtype == "AAAA":
            out.append(f"2001:db8::{rng.randint(1, 999):x}")
        elif rdtype == "NS":
            out.append(rand_owner(rng, suffixes).to_text())
        elif rdtype == "CNAME":
            return [rand_owner(rng, suffixes).to_text()]
        elif rdtype == "MX":
            out.append(f"{rng.randint(1, 50)} {rand_owner(rng, suffixes).to_text()}")
        elif rdtype == "TXT":
            out.append(f'"v=txt{rng.randint(1, 99)}"')
        elif rdtype == "PTR":
            out.append(rand_owner(rng, suffixes).to_text())
        elif rdtype == "SRV":
            out.append(f"10 5 {rng.randint(80, 9000)} {rand_owner(rng, suffixes).to_text()}")
        elif rdtype == "SOA":
            mname = rand_owner(rng, suffixes).to_text()
            rname = rand_owner(rng, suffixes).to_text()
            return [f"{mname} {rname} 1 3600 600 86400 300"]
    return out


def build_message(rng: random.Random) -> dns.message.Message:
    msg = dns.message.Message(id=rng.randint(0, 65535))
    msg.use_edns(edns=False)
    suffixes = [rand_suffix(rng) for _ in range(4)]

    qname = rand_owner(rng, suffixes)
    msg.question.append(dns.rrset.from_text(qname, 0, "IN", rng.choice(["A", "AAAA", "MX", "TXT"])))

    target_rrs = rng.randint(20, 200)
    rr_types = ["A", "AAAA", "NS", "CNAME", "MX", "TXT", "PTR", "SRV", "SOA"]
    total = 0
    while total < target_rrs:
        sec_idx = rng.randint(0, 2)
        sec = [msg.answer, msg.authority, msg.additional][sec_idx]
        owner = rand_owner(rng, suffixes)
        rdtype = rng.choice(rr_types)
        rdatas = make_rdata_list(rng, rdtype, suffixes)
        # Avoid duplicate rrsets with identical (owner, rdtype) in a section
        if any(r.name == owner and r.rdtype.name == rdtype for r in sec):
            continue
        sec.append(dns.rrset.from_text(owner, 60, "IN", rdtype, *rdatas))
        total += len(rdatas)
    return msg


def expected_entries(msg: dns.message.Message) -> list[tuple[str, str, int, int]]:
    out: list[tuple[str, str, int, int]] = []
    for rrset in msg.question:
        out.append(("qd", rrset.name.to_text(), rrset.rdtype.value, rrset.rdclass.value))
    for sec_name, sec in (("an", msg.answer), ("ns", msg.authority), ("ar", msg.additional)):
        for rrset in sec:
            for _ in rrset:
                out.append((sec_name, rrset.name.to_text(), rrset.rdtype.value, rrset.rdclass.value))
    return sorted(out)


def skip_wire_name(wire: bytes, off: int) -> tuple[int, bool]:
    saw_ptr = False
    p = off
    while True:
        b = wire[p]
        if b == 0:
            return p + 1, saw_ptr
        if b >= 0xC0:
            return p + 2, True
        p += 1 + b


def wire_has_pointer_in_name(wire: bytes) -> bool:
    qd = int.from_bytes(wire[4:6], "big")
    an = int.from_bytes(wire[6:8], "big")
    ns = int.from_bytes(wire[8:10], "big")
    ar = int.from_bytes(wire[10:12], "big")
    p = 12
    saw = False
    for _ in range(qd):
        p, ptr = skip_wire_name(wire, p)
        saw = saw or ptr
        p += 4
    for _ in range(an + ns + ar):
        p, ptr = skip_wire_name(wire, p)
        saw = saw or ptr
        rdlen = int.from_bytes(wire[p + 8 : p + 10], "big")
        p += 10 + rdlen
    return saw


def parse_cli_blocks(stdout: str) -> list[list[tuple[str, str, int, int]]]:
    blocks: list[list[tuple[str, str, int, int]]] = []
    cur: list[tuple[str, str, int, int]] = []
    for line in stdout.splitlines():
        if line == "---":
            blocks.append(sorted(cur))
            cur = []
        elif line == "ERR":
            cur.append(("ERR", "", -1, -1))
        else:
            sec, text, rtype, rclass = line.split(" ", 3)
            cur.append((sec, text, int(rtype), int(rclass)))
    return blocks


def dnspython_fails(wire: bytes) -> bool:
    try:
        dns.message.from_wire(wire)
        return False
    except Exception:
        return True


def make_negative_cases(rng: random.Random, valid_wires: list[bytes]) -> list[tuple[str, bytes]]:
    neg: list[tuple[str, bytes]] = []

    # 1. Trailing junk after valid messages
    for i in range(10):
        w = valid_wires[i]
        junk = rng.randbytes(rng.randint(1, 16))
        neg.append(("trailing_junk", w + junk))
    neg.append(("trailing_junk", valid_wires[0] + b"\x00"))
    neg.append(("trailing_junk", valid_wires[0] + b"\xde\xad\xbe\xef"))

    # 2. Truncation at every byte boundary of a valid message (cut=0 tested separately because --stdin skips blank lines)
    sample = valid_wires[0]
    for cut in range(1, len(sample)):
        neg.append(("truncated", sample[:cut]))

    # 3. Header counts larger than the data
    for offset in (4, 6, 8, 10):
        buf = bytearray(valid_wires[0])
        cnt = int.from_bytes(buf[offset : offset + 2], "big") + 1
        buf[offset : offset + 2] = cnt.to_bytes(2, "big")
        neg.append(("overcount", bytes(buf)))
    neg.append(("overcount", bytes([0, 1, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]) + b"\x00" * 8))

    # 4. rdlength past the end of the packet
    base_msg = dns.message.Message(id=0x1234)
    base_msg.use_edns(edns=False)
    base_msg.question.append(dns.rrset.from_text("www.example.com.", 0, "IN", "A"))
    base_msg.answer.append(dns.rrset.from_text("www.example.com.", 60, "IN", "A", "1.2.3.4"))
    base_wire = bytearray(base_msg.to_wire())
    # Last RR ends at len(base_wire); rdlen is 2 bytes before the 4-byte A rdata
    rdlen_pos = len(base_wire) - 6
    for delta in (1, 10, 1000):
        bad = bytearray(base_wire)
        bad[rdlen_pos : rdlen_pos + 2] = (4 + delta).to_bytes(2, "big")
        neg.append(("rdlength_past_end", bytes(bad)))

    return neg


def main() -> int:
    rng = random.Random(20260402)
    msgs = [build_message(rng) for _ in range(50)]
    wires = [m.to_wire() for m in msgs]

    if not any(wire_has_pointer_in_name(w) for w in wires):
        print("UNEXPECTED: no message contained a compression pointer in a name position")
        return 1

    stdin_text = "\n".join(to_hex(w) for w in wires) + "\n"
    blocks = parse_cli_blocks(run_cli_stdin(["names", "--stdin"], stdin_text))

    if len(blocks) != len(msgs):
        print(f"UNEXPECTED block count mismatch: got {len(blocks)}, expected {len(msgs)}")
        return 1

    unexpected = 0
    total_rrs = 0
    for i, (m, got) in enumerate(zip(msgs, blocks)):
        exp = expected_entries(m)
        total_rrs += len(exp)
        if got != exp:
            print(f"UNEXPECTED message {i}: got {len(got)} entries, expected {len(exp)}")
            unexpected += 1

    print(f"Messages tested: {len(msgs)}, total entries: {total_rrs}")
    print(f"UNEXPECTED disagreements: {unexpected}")
    if unexpected:
        return 1

    neg_cases = make_negative_cases(rng, wires)
    neg_stdin = "\n".join(to_hex(w) for _, w in neg_cases) + "\n"
    neg_blocks = parse_cli_blocks(run_cli_stdin(["names", "--stdin"], neg_stdin))
    if len(neg_blocks) != len(neg_cases):
        print(f"UNEXPECTED negative block count mismatch: got {len(neg_blocks)}, expected {len(neg_cases)}")
        return 1

    neg_counts: dict[str, int] = {}
    neg_unexpected = 0
    for i, ((cat, w), got) in enumerate(zip(neg_cases, neg_blocks)):
        neg_counts[cat] = neg_counts.get(cat, 0) + 1
        if not dnspython_fails(w):
            print(f"UNEXPECTED [{cat}] case {i}: dnspython accepted negative case")
            neg_unexpected += 1
        if got != [("ERR", "", -1, -1)]:
            print(f"UNEXPECTED [{cat}] case {i}: ours={got!r}, expected ERR")
            neg_unexpected += 1

    # Also check 0-byte (empty) truncation via direct CLI invocation
    import subprocess
    from common import ROOT, find_binary
    empty_proc = subprocess.run(
        find_binary() + ["names", ""],
        capture_output=True,
        text=True,
        cwd=ROOT,
        check=False,
    )
    if empty_proc.returncode != 1 or empty_proc.stdout.strip() != "ERR" or not dnspython_fails(b""):
        print(f"UNEXPECTED [truncated] empty input: rc={empty_proc.returncode}, out={empty_proc.stdout!r}")
        return 1
    neg_counts["truncated"] = neg_counts.get("truncated", 0) + 1

    for req_cat in ("trailing_junk", "truncated", "overcount", "rdlength_past_end"):
        if neg_counts.get(req_cat, 0) == 0:
            print(f"UNEXPECTED: missing negative category {req_cat}")
            return 1

    print("Negative cases:")
    for cat, n in sorted(neg_counts.items()):
        print(f"  {cat}: {n}")
    print(f"UNEXPECTED negative disagreements: {neg_unexpected}")
    if neg_unexpected:
        return 1

    # Performance regression check: ~65 KB valid message with 5,401 RRs sharing a 255-byte name
    long_name = dns.name.Name([b"a" * 63, b"b" * 63, b"c" * 63, b"d" * 61, b""])
    hdr = bytes([0x12, 0x34, 0x81, 0x80, 0x00, 0x00, 0x15, 0x19, 0x00, 0x00, 0x00, 0x00])
    rrs = bytearray()
    for i in range(5401):
        owner = long_name.to_wire() if i == 0 else bytes([0xC0, 0x0C])
        rtype = 65280 + (i % 250)
        rclass = 65280 + (i // 250)
        rrs.extend(owner + rtype.to_bytes(2, "big") + rclass.to_bytes(2, "big") + bytes([0, 0, 0, 60, 0, 0]))
    perf_wire = hdr + bytes(rrs)
    perf_msg = dns.message.from_wire(perf_wire)
    t0 = time.perf_counter()
    perf_blocks = parse_cli_blocks(run_cli_stdin(["names", "--stdin"], to_hex(perf_wire) + "\n"))
    elapsed = time.perf_counter() - t0
    if len(perf_blocks) != 1 or perf_blocks[0] != expected_entries(perf_msg):
        print("UNEXPECTED: 65 KB performance regression message mismatch")
        return 1
    if elapsed >= 5.0:
        print(f"UNEXPECTED: 65 KB message took {elapsed:.3f}s (>= 5.0s limit)")
        return 1
    print(f"65 KB regression ({len(perf_wire)} B, 5401 RRs): {elapsed:.3f}s (< 5.0s)")

    # Single-shot `names <hex>` CLI tests (valid and malformed)
    valid_sample = wires[0]
    exp_sample = expected_entries(msgs[0])
    single_valid = subprocess.run(
        find_binary() + ["names", to_hex(valid_sample)],
        capture_output=True,
        text=True,
        cwd=ROOT,
        check=False,
    )
    if single_valid.returncode != 0:
        print(f"UNEXPECTED [single_shot/names valid]: rc={single_valid.returncode}")
        return 1
    got_single = []
    for line in single_valid.stdout.splitlines():
        sec, text, rtype, rclass = line.split(" ", 3)
        got_single.append((sec, text, int(rtype), int(rclass)))
    if sorted(got_single) != exp_sample:
        print("UNEXPECTED [single_shot/names valid]: entries mismatch")
        return 1

    for tag, args in [
        ("trailing_junk", ["names", to_hex(valid_sample + b"\x00")]),
        ("overcount_hdr", ["names", "00010000ffffffffffffffff"]),
        ("bad_hex", ["names", "zz"]),
        ("odd_hex", ["names", "0"]),
        ("missing_arg", ["names"]),
    ]:
        p = subprocess.run(find_binary() + args, capture_output=True, text=True, cwd=ROOT, check=False)
        if p.returncode != 1 or p.stdout.strip() != "ERR":
            print(f"UNEXPECTED [single_shot/names {tag}]: rc={p.returncode}, out={p.stdout!r}")
            return 1

    # Cross-RR repeated deep pointer chain (~8,000 hops embedded in RR0 RDATA, ~4,000 RRs pointing across the chain)
    chain_rdata = bytearray([0x00])
    ptr_offsets = [23]
    for _ in range(8000):
        cur = 23 + len(chain_rdata)
        prev = ptr_offsets[-1]
        chain_rdata.extend([0xC0 | (prev >> 8), prev & 0xFF])
        ptr_offsets.append(cur)
    rr0 = (
        b"\x00"
        + (16).to_bytes(2, "big")
        + (1).to_bytes(2, "big")
        + (60).to_bytes(4, "big")
        + len(chain_rdata).to_bytes(2, "big")
        + bytes(chain_rdata)
    )
    n_extra = 4000
    extra_rrs = bytearray()
    for i in range(n_extra):
        t = ptr_offsets[-(1 + (i % 500))]
        extra_rrs.extend(bytes([0xC0 | (t >> 8), t & 0xFF, 0, 1, 0, 1, 0, 0, 0, 60, 0, 0]))
    cross_hdr = bytes([0x12, 0x34, 0x81, 0x80, 0, 0]) + (1 + n_extra).to_bytes(2, "big") + bytes(4)
    cross_wire = cross_hdr + rr0 + bytes(extra_rrs)
    t0 = time.perf_counter()
    cross_blocks = parse_cli_blocks(run_cli_stdin(["names", "--stdin"], to_hex(cross_wire) + "\n"))
    cross_elapsed = time.perf_counter() - t0
    expected_cross = sorted([("an", ".", 16, 1)] + [("an", ".", 1, 1)] * n_extra)
    if len(cross_blocks) != 1 or cross_blocks[0] != expected_cross:
        print("UNEXPECTED: cross-RR 8000-hop chain mismatch")
        return 1
    if cross_elapsed >= 5.0:
        print(f"UNEXPECTED: cross-RR 8000-hop chain took {cross_elapsed:.3f}s (>= 5.0s limit)")
        return 1
    print(f"Cross-RR 8000-hop ({len(cross_wire)} B, {1 + n_extra} RRs): {cross_elapsed:.3f}s (< 5.0s)")

    # Large question count (13,000 empty-owner questions) vs dnspython
    qd_cnt = 13000
    qd_wire = (
        bytes([0x12, 0x34, 0x01, 0x00])
        + qd_cnt.to_bytes(2, "big")
        + bytes(6)
        + (b"\x00\x00\x01\x00\x01" * qd_cnt)
    )
    qd_msg = dns.message.from_wire(qd_wire)
    qd_blocks = parse_cli_blocks(run_cli_stdin(["names", "--stdin"], to_hex(qd_wire) + "\n"))
    if len(qd_blocks) != 1 or qd_blocks[0] != expected_entries(qd_msg):
        print("UNEXPECTED: 13,000-question message mismatch")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
