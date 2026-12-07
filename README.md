# lean4-dns-compress

[![CI](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml/badge.svg)](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml)

`lean4-dns-compress` is a DNS domain-name codec, presentation-text parser/formatter, and DNS message owner-name walker written in core Lean 4 (zero external Lean package dependencies). Formal proofs cover the wire codec (`DnsCompress/Proofs.lean`) and, as a supporting result, the pointer-cached message walker (`DnsCompress/MessageProofs.lean`) using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Presentation text (`Text.lean`), pure CLI formatting/parsing (`Cli.lean`), and the CLI I/O entrypoint (`Main.lean`) are tested, not proved.

## Supported functionality

- **Uncompressed domain-name wire encoding** (`DnsCompress.encodeName`): validates label lengths (`1..63`), total wire length (`<= 255`), and emits root-terminated DNS wire bytes without compression pointers.
- **Compressed domain-name wire decoding** (`DnsCompress.decodeName`): decodes uncompressed and compressed names from arbitrary message offsets while enforcing backward-only, non-overlapping pointer targets and 255-byte length bounds.
- **ASCII presentation text format** (`DnsCompress.Name.toText`, `DnsCompress.Name.ofText?`): formats and parses absolute dot-terminated domain names (`www.example.com.`, root `.`), supporting backslash escapes (`\.`, `\\`, etc.) and 3-digit decimal escapes (`\000`..`\255`).
- **DNS message owner-name traversal** (`DnsCompress.parseMessage`): validates the 12-byte header, walks all four sections (`qd`, `an`, `ns`, `ar`) with memoized pointer resolution (`goCached`), enforces exact packet-end consumption, and returns `(section, ownerName, rtype, rclass)` tuples.
- **CLI executable** (`dnscompress`): supports `encode`, `decode`, `decode --stdin`, `names`, and `names --stdin`.

## What the decoder accepts

The relational specification `DecodesAt` (`DnsCompress/Proofs.lean`) mirrors the wire decoder `go` (`DnsCompress/Codec.lean`) rule for rule:

- **Root byte (`DecodesAt.root`):** a `0x00` byte at `p < limit` ends the current label run and finishes wire consumption at `p + 1` (or at the first pointer if a pointer was already followed).
- **Label (`DecodesAt.label`):** a length byte `b` in `1..63` (`0 < b < 64`) at `p < limit`, followed by `b` payload octets within `p + 1 + b <= limit`, prepended to the rest of the name.
- **255-byte total limit (`DecodesAt.label`):** total expanded uncompressed wire length (`wireLen n = 1 + sum (1 + label.length)`) must satisfy `wireLen n <= 255` (at most 127 1-byte labels or 250 payload bytes across 4 labels).
- **Pointer form and 14-bit offset (`DecodesAt.ptr`):** a header byte `b1 >= 192` (`0xC0..0xFF`, top two bits `11`) and second byte `b2` at `p + 1 < limit` encode a 14-bit target offset `t = (b1 - 192) * 256 + b2` (`0..16383`) and stop outer consumption at `p + 2`.
- **Reserved label types rejected:** header bytes `64..191` (`0x40..0xBF`, top two bits `01` or `10`) match no `DecodesAt` constructor and return `none`.
- **Strict backward pointer rule (`t < start`):** every pointer target `t` must be strictly less than `start`, the start offset of the current label run. This rejects cycles, forward pointers, and jumps back into the current label run, yielding the lexicographic termination measure `(start, buf.size - p)`.
- **Limit tightening rule (`Nat.min limit start`):** on each pointer jump, `limit` shrinks to `Nat.min limit start`, rejecting target label runs that cross `start` and overlap earlier segments. Concrete 8-byte example at offset `4`: `05 41 41 41 c0 00 00 00` jumps from `4` to `t = 0` with `limit = 4`, where label length `5` requires `0 + 1 + 5 = 6 <= 4` and is rejected (`ERR`).
- **No hop cap:** `DecodesAt` places no fixed cap on pointer hop count; strict `t < start` progress bounds chains to at most `16,384` hops.

| Behavior | This decoder | `dnspython` (`2.9.2`) | RFC 1035 wording |
| --- | --- | --- | --- |
| Forward pointers | Rejected (`t < start`) | Rejected (`BadPointer`) | Mentions prior occurrence; some resolvers allow forward pointers |
| Pointer chains `> 16` hops | Accepted (up to 16,384 hops) | Rejected at hop 17 (`PointerChainTooLong`) | No fixed hop limit specified |
| Target label run overlapping caller (`e' > start`) | Rejected (`Nat.min limit start`) | Rejected (`restrict_end` `FormError`) | Ambiguous without overlap guard |
| Relative presentation names (no trailing `.`) | Rejected (`ofText?` returns `none`) | Rejected when `origin=None`; resolved when `origin` set | Zone/origin dependent |
| Duplicate identical RRs in a section | Preserved (one entry per wire RR) | Deduplicated within an `RRset` | Wire counts list RRs verbatim |
| Non-ASCII presentation text | Rejected (`c.toNat < 128`) | Encoded via IDNA / Punycode | ASCII host/label conventions; IDNA added later |

## CLI contract

- **Single-shot commands** (`encode <text>`, `decode <offset> <hex>`, `names <hex>`, `--help` / `-h`):
  - Success writes the result to `stdout` (`stderr` empty) and exits with code `0` (`names` prints one line per entry, so an empty 0-RR message prints no lines).
  - Invalid arguments or malformed inputs write `ERR` to `stdout` (`stderr` empty) and exit with code `1`.
  - Leading/trailing spaces in arguments are rejected (e.g. `decode " 0" "00"` returns `ERR`).
- **Streaming commands** (`decode --stdin`, `names --stdin`):
  - Only a single trailing `\n` or `\r\n` line terminator is stripped per input line; leading/trailing spaces and tabs are preserved (matching single-shot validation).
  - Every non-EOF line produces exactly one response on `stdout` (`OK <consumed> <name>` or `ERR` for `decode --stdin`; zero or more entry lines followed by `---`, or `ERR` followed by `---`, for `names --stdin`), including blank or whitespace-only lines (`ERR`).
  - Empty stdin (immediate EOF) produces no output and exits with code `0`; invalid UTF-8 bytes in stdin do not crash the process and produce `ERR`.
  - Streaming commands exit with code `0` (`stderr` empty) when stdin reaches EOF.

## Building, running, and testing

Requires Lean 4 `leanprover/lean4:v4.36.0` (via `elan`) and, for differential tests, Python 3.13 with `dnspython==2.9.2`. Each command below is a single statement and works in both Windows PowerShell 5.1 and POSIX `sh`/`bash`:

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

Run the differential tests against `dnspython`:

- Linux / macOS (`python3`):
  ```sh
  python3 tests/diff_name.py
  python3 tests/diff_message.py
  ```
- Windows PowerShell (`py`):
  ```powershell
  py tests/diff_name.py
  py tests/diff_message.py
  ```

CLI examples (run directly with `./.lake/build/bin/dnscompress` after `lake build`, or via `lake exe dnscompress`):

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

## Verification and testing boundary

### Formally verified (Lean 4 kernel + `leanchecker`, standard axioms only)

| Scope | Key properties proved | Main theorems |
| --- | --- | --- |
| Wire core (`DnsCompress/Proofs.lean`) | Termination (`go`), bounds safety (`byteAt_lt`, `decode_oob`, `decode_off_lt_end`, `decode_end_le`), output `Valid` invariant (`decode_valid`), encode soundness/completeness/injectivity, uncompressed round-trip, pointer expansion, exact `decodeName ↔ Decodes` equivalence including `0x40..0xBF` rejection | `decodeName_iff_Decodes`, `roundtrip`, `pointer_expand`, `encodeName_isSome_iff_Valid`, `encodeName_injective`, `decode_none_of_reserved`, `decode_off_lt_end`, `decode_end_le` |
| Supporting: Message & cache (`DnsCompress/MessageProofs.lean`) | Pointer-cached decoder equivalence (`decodeNameCached` = `decodeName`), exact `parseMessage ↔ ValidMessage` equivalence over header/sections/questions/RRs, all returned names `Valid`, `rtype`/`rclass < 65536`, header/truncation/trailing-byte rejection | `decodeNameCached_sound_complete`, `parseMessage_iff_ValidMessage`, `parseMessage_valid_names`, `parseMessage_rtypes_rclasses_lt`, `parseMessage_header_too_short`, `parseMessage_trailing_bytes`, `parseMessage_truncated` |

### Tested, not formally verified

- **`Text.lean` (`Name.toText`, `Name.ofText?`):** Validated by `Tests.lean` (`text_roundtrip_special`, `text_rejects_relative`, `text_non_ascii_and_oversized_rejected`) and `tests/diff_name.py` (`328` `ofText?` cases and `257` `toText` cases against `dnspython`).
- **`Cli.lean` (pure hex, decimal, line-ending, and command formatting):** Validated by `Tests.lean` (`cli_dec_and_hex_edge_cases`, `cli_pure_commands`) and `tests/diff_name.py` / `tests/diff_message.py`.
- **`Main.lean` I/O wrapper (`partial` stdin loops, exit codes, stdout/stderr):** Validated by `tests/diff_name.py` and `tests/diff_message.py`.
- **Performance and stack safety:** Tail-call compilation (`encodeLabelsAux`, `readBytesAux`, `walkQuestionsAux`, `walkRRsAux`), `65 KB` / `5,401`-RR throughput, `8,000`-hop cache behavior, and `13,000`-question traversal checked in `Tests.lean` and `tests/diff_message.py`.

### Not covered

- Compressing wire encoder (`encodeName` emits uncompressed bytes only).
- Names embedded inside RR RDATA or RRTYPE-specific RDATA syntax validation.
- EDNS0 / OPT semantics (treated as ordinary AR RRs) and extended label types (`0x40..0xBF` rejected).
- Case-insensitive DNS comparison and IDNA / non-ASCII presentation text.
- Structured error diagnostics (invalid inputs return `none` / `ERR` with no byte offset).
- Streaming packet API (`decodeName` and `parseMessage` require the full `ByteArray` in memory).

### Trusted base

- Lean 4 (`v4.36.0`) kernel, compiler, C code generator, and runtime.
- `Std.Data.HashMap` runtime behavior (`CacheValid` treats any lookup result conservatively and does not rely on hash-map completeness axioms to prove `decodeNameCached_sound_complete`, though runtime lookup performance depends on `Std.Data.HashMap`).
- Fidelity of the formal predicates (`Valid`, `Decodes`, `ValidMessage`) to RFC 1035 semantics.

## Authorship and AI assistance

Parts of this repository—including Lean code, proof scaffolding, test suites, and audit remediation—were developed with AI coding-assistant assistance. All formal claims are backed by the Lean 4 kernel (`v4.36.0`), `Audit.lean`, and `lake env leanchecker` across `Proofs`, `MessageProofs`, and `DnsCompress`, and runtime/CLI/text/compatibility behavior is checked by `Tests.lean` and the `dnspython` differential test suites.

## Related work

- P. Mockapetris, *Domain Names - Implementation and Specification*, RFC 1035, §4.1.4 ("Message compression"), November 1987 (<https://www.rfc-editor.org/rfc/rfc1035>).
- Bob Halley, *dnspython* (<https://github.com/rthalley/dnspython>).
