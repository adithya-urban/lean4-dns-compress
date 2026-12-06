# lean4-dns-compress

[![CI](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml/badge.svg)](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml)

`lean4-dns-compress` is a small DNS domain-name wire codec written in core Lean 4 (no external Lean packages). The verified core (`DnsCompress.Name`, `DnsCompress.Codec`, `DnsCompress.Proofs`) proves termination, index/out-of-bounds offset safety (`byteAt_lt`, `decode_oob`), output validity, uncompressed round trip, pointer expansion, and exact decoder soundness and completeness (`decodeName_iff_Decodes` against `Decodes`) using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with an unverified presentation-text codec, message owner-name walker, CLI, and differential tests against `dnspython`.

## Install and usage

Requires Lean 4 (`leanprover/lean4:v4.36.0` via `elan`). Build and run tests:

```sh
lake build
lake exe dnscompress-tests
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

## Verification status

| Property | Status | Where |
| --- | --- | --- |
| Termination on arbitrary bytes | Proved | `DnsCompress/Codec.lean` (`go`) |
| Bounds safety (`byteAt_lt`, `decode_oob` only; mid-name truncation is tested, not proved) | Proved | `DnsCompress/Proofs.lean` (`byteAt_lt`, `decode_oob`) |
| Validity of decoded names (for `some` outputs) | Proved | `DnsCompress/Proofs.lean` (`decode_valid`) |
| Bytes-consumed bound (`e ≤ buf.size` only) | Proved | `DnsCompress/Proofs.lean` (`decode_end_le`) |
| Uncompressed round trip (for `Valid` names) | Proved | `DnsCompress/Proofs.lean` (`roundtrip`) |
| Pointer expansion (single label-run + pointer step) | Proved | `DnsCompress/Proofs.lean` (`pointer_expand`) |
| Exact decoder soundness and completeness (`↔ Decodes`, covering reserved types `0x40..0xBF`, `t < start`, truncation, and `wireLen ≤ 255`) | Proved | `DnsCompress/Proofs.lean` (`DecodesAt`, `Decodes`, `decodeName_iff_Decodes`) |
| Text format (`toText` / `ofText?`) | Tested, not proved | `Tests.lean`, `tests/diff_name.py` |
| Message owner-name walker | Tested, not proved | `Tests.lean`, `tests/diff_message.py` |

## Pointer policy

The decoder (`go` in `DnsCompress/Codec.lean`) tracks `start`, the starting offset of the current label run, and requires every compression pointer target `t` to satisfy `t < start`. Requiring only `t < pointer_offset` would allow a label run that walks forward into its own pointer to loop indefinitely. Rejecting `t >= start` eliminates cycles and forward pointers and gives the lexicographic termination measure `(start, buf.size - p)`. Some decoders accept forward pointers, so this rule is stricter than the wording of RFC 1035.

## Trusted base

Proofs are checked by the Lean 4 kernel (`v4.36.0`) and depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean's compiler, C code generator, and runtime are not verified. The formal specifications reflect my reading of RFC 1035 §4.1.4. `Text.lean`, `Message.lean`, and `Main.lean` are unverified; tests provide evidence on sampled inputs and are not proofs.

## Not covered

- Compressing encoder (`encodeName` emits uncompressed wire format only)
- Names embedded inside RR RDATA (only owner names are decoded)
- EDNS0 / OPT records and extended label types (`0x40`, `0x80`)
- Pointer chains over 16 hops are accepted (strictly decreasing chains are decoded; `dnspython` rejects chains > 16 hops with `PointerChainTooLong`)
- No hop or step budget across a message (`parseMessage` has no pointer memoization or cross-RR step limit)
- ASCII-only text (`Name.ofText?` requires a trailing dot like `dnspython` with `origin=None`, and rejects non-ASCII characters without IDNA/Punycode)
- No case-insensitive DNS name comparison
- Structured error reasons (failures return `none` / `ERR`)

## AI assistance

Parts of this repository—including initial Lean proof/module drafting, test/CLI scaffolding, and audit-remediation edits—were written with AI coding-assistant help. Verification does not rely on trusting AI output: every theorem in `DnsCompress.Proofs` is checked by the Lean 4 kernel (`v4.36.0`) via `lake build`, `lake env leanchecker DnsCompress.Proofs`, and `#print axioms` (standard axioms `propext`, `Classical.choice`, `Quot.sound` only); compiled performance and unverified modules (`Text.lean`, `Message.lean`, `Main.lean`) were checked via `lake exe dnscompress-tests`, differential tests against `dnspython`, generated C IR inspection, and mutation/oracle fuzzing.

## Related work

- P. Mockapetris, *Domain Names - Implementation and Specification*, RFC 1035, §4.1.4 ("Message compression"), November 1987 (<https://www.rfc-editor.org/rfc/rfc1035>).
- Bob Halley, *dnspython* (<https://github.com/rthalley/dnspython>).
