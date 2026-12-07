# lean4-dns-compress

[![CI](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml/badge.svg)](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml)

`lean4-dns-compress` is a DNS domain-name codec, presentation-text parser/formatter, and DNS message owner-name walker written in core Lean 4 (zero external Lean package dependencies). Formal proofs cover the wire codec, pointer-cached decoder equivalence, presentation text round-trip, message section framing/traversal, and pure CLI parsing/formatting logic using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Supported functionality

- **Uncompressed domain-name wire encoding** (`DnsCompress.encodeName`): validates label lengths (`1..63`), total wire length (`<= 255`), and emits root-terminated DNS wire bytes without compression pointers.
- **Compressed domain-name wire decoding** (`DnsCompress.decodeName`): decodes uncompressed and compressed names from arbitrary message offsets while enforcing backward-only, non-overlapping pointer targets and RFC 1035 length bounds.
- **ASCII presentation text format** (`DnsCompress.Name.toText`, `DnsCompress.Name.ofText?`): formats and parses absolute dot-terminated domain names (`www.example.com.`, root `.`), supporting backslash escapes (`\.`, `\\`, etc.) and 3-digit decimal escapes (`\000`..`\255`).
- **DNS message owner-name traversal** (`DnsCompress.parseMessage`): validates the 12-byte header, walks all four sections (`qd`, `an`, `ns`, `ar`) with memoized pointer resolution (`goCached`), enforces exact packet-end consumption, and returns `(section, ownerName, rtype, rclass)` tuples.
- **CLI executable** (`dnscompress`): supports `encode`, `decode`, `decode --stdin`, `names`, and `names --stdin`.

## Deliberately not supported

- **Compressing encoder**: `encodeName` emits uncompressed wire bytes only.
- **RDATA parsing or RR-type validation**: `parseMessage` checks RR header fields and `rdlength` bounds (`p + 10 + rdlength <= buf.size`) and skips RDATA verbatim without decoding names embedded inside RDATA (e.g., `NS`, `CNAME`, `MX`, `SOA`).
- **EDNS0 / OPT semantics and extended label types**: label headers in `0x40..0xBF` (extended/reserved label types) are rejected by `decodeName`.
- **IDNA / Unicode**: presentation text (`Name.ofText?`) is strictly ASCII and requires a trailing unescaped dot (matching `dnspython` with `origin=None`); non-ASCII UTF-8 input is rejected.
- **Case-insensitive DNS comparison**: labels preserve exact byte values.
- **Structured error diagnostics**: invalid inputs return `none` at the library boundary and `ERR` on CLI stdout.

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

## Pointer and decompression policy

The decoder (`go` in [Codec.lean](file:///DnsCompress/Codec.lean)) tracks `start` (the start offset of the current label run) and `limit` (exclusive upper bound on label-run reads, initialized to `buf.size` and tightened to `Nat.min limit start` on each pointer jump). Every compression pointer target `t` must satisfy `t < start`, and every label read in the target segment must remain strictly below `limit`.

- Requiring `t < start` (rather than only `t < pointer_offset`) prevents backward label runs from walking forward into an outer pointer and forming loops; tightening `limit` prevents target label runs from overlapping earlier segments.
- Strict backward progress yields the lexicographic termination measure `(start, buf.size - p)` checked by Lean's termination checker without `partial`.
- In `parseMessage`, `decodeNameCached` caches resolved `(labels, totalWireLen, topEndOffset)` entries per pointer offset in `Std.Data.HashMap` and re-checks `eTop <= Nat.min limit start` and `total + sLen + 1 <= 255` before reusing cached suffixes, matching `decodeName` identically (`decodeNameCached_sound_complete`).

## Building, running, and testing

Requires Lean 4 `leanprover/lean4:v4.36.0` (via `elan`) and, for differential tests, Python 3.13 with `dnspython==2.9.2`.

```sh
lake clean && lake build
# On Linux, raise the stack limit if needed when replaying the full DnsCompress umbrella target:
ulimit -s unlimited
lake env leanchecker DnsCompress.Proofs
lake env leanchecker DnsCompress.TextProofs
lake env leanchecker DnsCompress.MessageProofs
lake env leanchecker DnsCompress.CliProofs
lake env leanchecker DnsCompress
lake exe dnscompress-tests
python tests/diff_name.py
python tests/diff_message.py
```

CLI examples:

```sh
$ lake exe dnscompress encode www.example.com.
03777777076578616d706c6503636f6d00

$ lake exe dnscompress decode 0 03777777076578616d706c6503636f6d00
OK 17 www.example.com.

$ lake exe dnscompress decode 3 016100026263c000
OK 5 bc.a.

$ lake exe dnscompress names 12348180000100010000000003777777076578616d706c6503636f6d0000010001c00c000100010000003c000401020304
qd www.example.com. 1 1
an www.example.com. 1 1
```

## Verification and testing boundary

### Formally verified (Lean 4 kernel + `leanchecker`, standard axioms only)

| Module | Key properties proved | Main theorems |
| --- | --- | --- |
| Wire core (`DnsCompress/Proofs.lean`) | Bounds safety (`byteAt_lt`, `decode_oob`, `decode_off_lt_end`, `decode_end_le`), output `Valid` invariant, encode soundness/completeness/injectivity, uncompressed round-trip, pointer expansion, exact `↔ Decodes` spec including `0x40..0xBF` rejection | `decodeName_iff_Decodes`, `roundtrip`, `encodeName_isSome_iff_Valid`, `encodeName_injective`, `decode_none_of_reserved`, `decode_off_lt_end` |
| Presentation text (`DnsCompress/TextProofs.lean`) | Parsed names satisfy `Valid`, round-trip `ofText? (toText n) = some n` on `Valid n`, `toText` injectivity on `Valid`, text-to-wire-to-text consistency, safe `utf8ByteSize` guard | `Name.ofText?_valid`, `Name.ofText?_toText`, `Name.toText_injective_on_Valid`, `Name.encodeName_ofText?`, `Name.ofText?_toText_decode` |
| Message & cache (`DnsCompress/MessageProofs.lean`) | Pointer-cached decoder soundness/completeness (`decodeNameCached` = `decodeName`), exact `parseMessage ↔ ValidMessage` equivalence over header/sections/questions/RRs, all returned names `Valid`, `rtype`/`rclass < 65536`, header/truncation/trailing-byte rejection | `decodeNameCached_sound_complete`, `parseMessage_iff_ValidMessage`, `parseMessage_valid_names`, `parseMessage_rtypes_rclasses_lt`, `parseMessage_header_too_short`, `parseMessage_trailing_bytes`, `parseMessage_truncated` |
| Pure CLI logic (`DnsCompress/CliProofs.lean`) | Hex nibble & byte round-trip (lowercase and uppercase `A..F`), hex completeness/length/odd-length rejection, exact decimal digit characterization (rejecting empty/sign/underscore), `↔` and soundness specs for `runDecodeLine`, `runEncode`, `runNamesHex`, `processDecodeStdinLine`, and `processNamesStdinLine` (`"---"` / `"ERR"` framing) | `parseHex_toHex`, `parseHex_toHexUpper`, `parseHex_isSome_iff`, `parseHex_odd_length`, `parseDecNat?_some_iff`, `runDecodeLine_iff`, `runDecodeLine_sound`, `runEncode_iff`, `runEncode_roundtrip`, `runNamesHex_iff`, `runNamesHex_sound`, `processDecodeStdinLine_iff`, `processDecodeStdinLine_sound`, `processNamesStdinLine_err_iff`, `processNamesStdinLine_last` |

### Tested, not formally verified

- **`Main.lean` I/O wrapper**: argument dispatch (`--help`, `decode`, `names`, `--stdin`), stdin line reading, `IO.println` output, and process exit codes (`0` vs `1`) are verified by CLI integration tests (`tests/diff_name.py`, `tests/diff_message.py`), not Lean proofs (because `decodeStdinLoop` and `namesStdinLoop` are `partial` I/O loops).
- **Performance and memory/stack behavior**: tail-call compilation (`goto _start` loops in generated C IR, including `encodeLabelsAux` and `readBytesAux`), `65 KB` / `5,401`-RR throughput, `8,000`-hop cross-RR cache behavior, and `13,000`-question traversal are checked empirically in `Tests.lean` and `tests/diff_message.py`.
- **`Name.ofText?` completeness on non-canonical escapes**: left-inverse on `toText` (`ofText?_toText`) and soundness (`ofText?_valid`) are proved; completeness for arbitrary redundant escapes (e.g., `\a.`) and general CRLF stripping (`stripLineEnding` on `\r\n` strings) are verified by tests.

### Trusted base

- Lean 4 (`v4.36.0`) kernel, compiler, C code generator, and runtime.
- `Std.Data.HashMap` runtime behavior (note: `CacheValid` treats any lookup result conservatively and does not rely on hash-map completeness axioms to prove `decodeNameCached_sound_complete` soundness or completeness, though runtime lookup performance depends on `Std.Data.HashMap`).
- Fidelity of the formal predicates (`Valid`, `Decodes`, `ValidMessage`) to RFC 1035 semantics.

## Known compatibility differences vs `dnspython`

- **Deep pointer chains (>16 hops)**: `decodeName` and `parseMessage` accept arbitrary strictly backward chains (`t < start`); `dnspython` rejects chains deeper than 16 pointers with `PointerChainTooLong`.
- **RDATA validation**: `dnscompress` only validates RR framing (`rdlength` within buffer); `dnspython` parses and validates RDATA syntax for well-known RRTYPEs (so e.g. `TYPE=A` with `rdlength=2` or `TYPE=NS` with `rdlength=0` is accepted by `dnscompress` and rejected by `dnspython`).
- **Forward pointers**: both `dnscompress` (`t < start`) and `dnspython` reject forward pointers, though this is stricter than permissive readings of RFC 1035 §4.1.4.
- **Non-ASCII domain names**: `Name.ofText?` is ASCII-only and rejects UTF-8 strings such as `"café."`, whereas `dnspython.name.from_text` performs IDNA/Punycode encoding.

## Current limitations

- `encodeName` produces uncompressed wire bytes only and does not support emitting compression pointers.
- `decodeName` and `parseMessage` return `Option` (`none` on error) with no diagnostic error code or byte offset of failure.
- No streaming parser API; the entire packet must be present in a `ByteArray`.

## Authorship and AI assistance

Parts of this repository—including Lean code, proof scaffolding, test suites, and audit remediation—were developed with AI coding-assistant assistance. All formal claims are backed by the Lean 4 kernel (`v4.36.0`) and `lake env leanchecker` across every proof module (`Proofs`, `TextProofs`, `MessageProofs`, `CliProofs`, and `DnsCompress`), and runtime/CLI/compatibility behavior is checked by `Tests.lean` and the `dnspython` differential test suites.

## Related work

- P. Mockapetris, *Domain Names - Implementation and Specification*, RFC 1035, §4.1.4 ("Message compression"), November 1987 (<https://www.rfc-editor.org/rfc/rfc1035>).
- Bob Halley, *dnspython* (<https://github.com/rthalley/dnspython>).
