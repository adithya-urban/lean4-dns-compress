# lean4-dns-compress

[![CI](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml?query=branch%3Amain)

`lean4-dns-compress` is a DNS wire-format domain-name codec, presentation-text converter, and message owner-name walker written in core Lean 4 with zero external Lean packages.

## Proved vs. Trusted

| Component | Guarantee | Mechanism & Scope |
| :--- | :--- | :--- |
| Wire codec (`Codec.lean`, `Proofs.lean`) | **Formally proved** | Terminating (`(start, buf.size - p)`), bounds-safe, `Valid` (`1..63`-byte labels, `<= 255` wire bytes), uncompressed `roundtrip`, `pointer_expand`, and `decodeName ↔ Decodes` (rejecting `0x40..0xBF`), checked via `Audit.lean` + `leanchecker --fresh` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only). |
| Message & pointer cache (`Message.lean`, `MessageProofs.lean`) | **Formally proved** | `decodeNameCached` matches `decodeName` (`CacheValid`); `parseMessage ↔ ValidMessage` rejects `<12`-byte headers, truncations, and trailing bytes (`rdlength <= buf.size`, owner names only). |
| Text & CLI (`Text.lean`, `Cli.lean`, `Main.lean`) | **Tested only** | `Name.toText` / `Name.ofText?`, hex/decimal parsing, `--stdin` framing, exit codes, and `partial` EOF loops checked by `Tests.lean` (`33` checks) and `dnspython` differential suites (`5,560` names, `50` valid + `2,384` malformed messages). |
| Trusted / Out of scope | **Assumed or excluded** | Lean `v4.36.0` kernel, C codegen, and runtime; `Std.Data.HashMap` runtime lookup performance; no compressing encoder, no RDATA-embedded name decoding, and no IDNA/UTF-8 text parsing. |

## 15-second demo (no Lean install required)

Download a pre-built binary from [GitHub Releases](https://github.com/adithya-urban/lean4-dns-compress/releases/latest) (`linux-x86_64`, `macos-arm64`, or `windows-x86_64`), or build with `lake build`, then pipe a live DNS query to `1.1.1.1` straight into `dnscompress names --stdin` (uses Python stdlib only):

```sh
# Linux / macOS
python3 -c "import socket; s=socket.socket(2,2); s.sendto(bytes.fromhex('12340100000100000000000003777777076578616d706c6503636f6d0000010001'),('1.1.1.1',53)); print(s.recv(4096).hex())" | ./dnscompress names --stdin
```

```powershell
# Windows PowerShell 5.1
py -c "import socket; s=socket.socket(2,2); s.sendto(bytes.fromhex('12340100000100000000000003777777076578616d706c6503636f6d0000010001'),('1.1.1.1',53)); print(s.recv(4096).hex())" | .\dnscompress.exe names --stdin
```

```text
qd www.example.com. 1 1
an www.example.com. 1 1
an www.example.com. 1 1
---
```

## How to build and run

Requires Lean `leanprover/lean4:v4.36.0` (via `elan`), plus Python 3.13 with `dnspython==2.9.2` for the differential tests. Each command works in both Windows PowerShell 5.1 and POSIX shells:

```sh
lake clean
lake build
lake env lean Audit.lean
lake env leanchecker DnsCompress.Name
lake env leanchecker DnsCompress.Codec
lake env leanchecker DnsCompress.Text
lake env leanchecker DnsCompress.Message
lake env leanchecker DnsCompress.Cli
lake env leanchecker DnsCompress.Proofs
lake env leanchecker DnsCompress.MessageProofs
lake env leanchecker --fresh DnsCompress
lake exe dnscompress-tests
```

Run the differential tests (`py` on Windows PowerShell, `python3` on Linux/macOS):

```sh
py tests/diff_name.py
py tests/diff_message.py
```

```sh
python3 tests/diff_name.py
python3 tests/diff_message.py
```

Run the compiled binary directly (no stderr output):

```text
$ ./.lake/build/bin/dnscompress encode www.example.com.
03777777076578616d706c6503636f6d00

$ ./.lake/build/bin/dnscompress decode 0 03777777076578616d706c6503636f6d00
OK 17 www.example.com.

$ ./.lake/build/bin/dnscompress decode 3 016100026263c000
OK 5 bc.a.

$ ./.lake/build/bin/dnscompress names 12348180000100010000000003777777076578616d706c6503636f6d0000010001c00c000100010000003c000401020304
qd www.example.com. 1 1
an www.example.com. 1 1
```

Single-shot commands exit `0` on success and `1` with `ERR` on invalid input; `decode` outputs `OK <consumed_bytes> <name>` where `<consumed_bytes>` is `endOff - off`. `decode --stdin` (`<offset> <hex>` per line) and `names --stdin` (`<hex>` per line) strip one trailing `\n` or `\r\n` per line and exit `0` at EOF; `names --stdin` appends `---` after each message's output lines (or after `ERR`).

## What is proved

Core wire codec (`DnsCompress/Proofs.lean`, re-checked via `Audit.lean` and `leanchecker`):

- Termination (`go` in `Codec.lean`): proved via lexicographic measure `(start, buf.size - p)` using `t < start`.
- Bounds safety (`byteAt_lt`, `decode_oob`, `decode_off_lt_end`, `decode_end_le`): successful reads stay within `buf.size`, out-of-bounds offsets return `none`, and `off < endOff <= buf.size`.
- Output and encoding invariants (`decode_valid`, `encodeName_isSome_iff_Valid`, `encodeName_injective`, `roundtrip`, `pointer_expand`, plus supporting `Audit.lean` lemmas `isValidBool_iff_Valid`, `encodeLabel_none_of_invalid`, `encodeName_none_of_invalid`, `encodeName_valid`, `encodeName_complete`): decoded names satisfy `Valid` (`1..63`-byte labels, `<= 255` wire bytes including trailing `0x00`), `encodeName` succeeds iff `Valid`, `encodeName` is injective, uncompressed round-trips preserve name and consumed length, and label runs followed by backward non-overlapping pointers (`e' <= off`) expand to `ls ++ s`.
- Exact decoder equivalence (`decodeName_iff_Decodes`, `decode_none_of_reserved`): `decodeName buf off = some (n, endOff) ↔ Decodes buf off n endOff`, rejecting reserved label headers `0x40..0xBF`.

Supporting message and cache proofs (`DnsCompress/MessageProofs.lean`):

- `decodeNameCached_sound_complete`: pointer-cached decoding in `Message.lean` matches `decodeName` identically while preserving `CacheValid`.
- `parseMessage_iff_ValidMessage`, `parseMessage_valid_names`, `parseMessage_rtypes_rclasses_lt`, `parseMessage_header_too_short`, `parseMessage_trailing_bytes`, `parseMessage_truncated`: `parseMessage` matches `ValidMessage` (header, all four sections, exact buffer end), rejects `<12`-byte headers, strict prefix truncations, and trailing bytes, and yields `Valid` owner names with 16-bit types/classes.

## What is only tested

- **Presentation text (`Text.lean`):** `Name.toText` (backslash-escaping `"`, `$`, `(`, `)`, `.`, `;`, `@`, `\` and using `\DDD` for bytes `< 0x21` or `> 0x7E`) and `Name.ofText?` are checked by `Tests.lean` (`33` passing Lean checks) and `tests/diff_name.py` (`328` `ofText?` cases and `257` `toText` byte-escaping cases against `dnspython`, `0` unexpected disagreements).
- **Pure CLI logic (`Cli.lean`) and process I/O (`Main.lean`):** decimal/hex parsing, `--stdin` CRLF/blank/invalid-UTF-8 handling, exit codes, and `partial` EOF loops are checked by `Tests.lean` and `tests/diff_name.py` (`5,560` name cases + `21` CLI cases) / `tests/diff_message.py` (`50` valid + `2,384` malformed messages).
- **Throughput and tail-call stack safety:** `65 KB` (`5,401` RRs), `8,000`-hop cross-RR cache chains, `13,000`-question messages, and `20,000`-item `readBytes`/`encodeLabels` calls are checked empirically in `Tests.lean` and `tests/diff_message.py`.

## Known differences from `dnspython` and the RFC

- **Forward pointers:** rejected here (`t < start`) and in `dnspython` (`BadPointer`), stricter than permissive readings of RFC 1035 §4.1.4.
- **Pointer hop depth:** no fixed hop-count cap (bounded only by 14-bit backward targets `t < Nat.min start 16384`, so valid non-overlapping 2-byte pointers allow at most `8,193` hops), whereas `dnspython` raises `PointerChainTooLong` at hop 17.
- **Overlapping pointer targets:** `limit` shrinks to `Nat.min limit start` on each jump (matching `dnspython`'s `restrict_end`); e.g. `05 41 41 41 c0 00 00 00` at offset `4` is rejected by both (`ERR` / `FormError`).
- **Relative presentation names:** `Name.ofText?` requires a trailing dot and returns `none` otherwise (matching `dnspython` with `origin=None`).
- **Duplicate RRs:** `parseMessage` returns one entry per wire RR, whereas `dnspython` deduplicates identical RRs within an `RRset`.
- **Non-ASCII text and RDATA validation:** `Name.ofText?` rejects non-ASCII UTF-8 (no IDNA/Punycode, unlike `dnspython`), and `parseMessage` checks `rdlength <= buf.size` without parsing RDATA syntax or EDNS0 OPT semantics.

## Limits

- `encodeName` emits uncompressed wire bytes only.
- Names embedded inside RR RDATA (such as `NS`, `CNAME`, `MX`, `SOA`, `PTR`, `SRV`) are not decoded; `parseMessage` handles owner names only.
- Extended label types (`0x40..0xBF`) are rejected.
- Failures return `none` / `ERR` with no byte offset or diagnostic code.
- Inputs must fit in a single `ByteArray` in memory; label bytes are compared case-sensitively.

## AI-assistance disclosure

## AI-assistance disclosure

Implemented and proved with AI coding-assistant generation under the owner's architectural direction, constraints, and multi-round adversarial verification (`dnspython` differential fuzzing and `leanchecker` re-checks). All formal guarantees are checked by the Lean 4 kernel (`v4.36.0`) and `Audit.lean` (`propext`, `Classical.choice`, `Quot.sound` only).

## Reporting issues

Open an issue at <https://github.com/adithya-urban/lean4-dns-compress/issues> with the command run, hex input, offset (if applicable), and observed vs. expected output.

## References

- P. Mockapetris, *Domain Names - Implementation and Specification*, RFC 1035, §4.1.4 ("Message compression"), November 1987 (<https://www.rfc-editor.org/rfc/rfc1035>).
- Bob Halley, *dnspython* (<https://github.com/rthalley/dnspython>).
