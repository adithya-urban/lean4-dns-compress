# lean4-dns-compress

[![CI](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml/badge.svg)](https://github.com/adithya-urban/lean4-dns-compress/actions/workflows/ci.yml)

`lean4-dns-compress` is a small DNS domain-name wire codec written in core Lean 4 (no external Lean packages). The verified core (`DnsCompress.Name`, `DnsCompress.Codec`, `DnsCompress.Proofs`) proves termination, bounds safety, output validity, uncompressed round trip, and pointer expansion using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with an unverified presentation-text codec, message owner-name walker, CLI, and differential tests against `dnspython`.

## Install and usage

Requires Lean 4 (`leanprover/lean4:v4.36.0` via `elan`). Build and run tests:

```sh
lake build
lake exe dnscompress-tests
```

CLI examples:

```sh
$ lake exe dnscompress encode www.example.com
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
| No out-of-bounds read | Proved | `DnsCompress/Proofs.lean` (`byteAt_lt`, `decode_oob`) |
| Validity of decoded names | Proved | `DnsCompress/Proofs.lean` (`decode_valid`) |
| Bytes-consumed bound | Proved | `DnsCompress/Proofs.lean` (`decode_end_le`) |
| Uncompressed round trip | Proved | `DnsCompress/Proofs.lean` (`roundtrip`) |
| Pointer expansion | Proved | `DnsCompress/Proofs.lean` (`pointer_expand`) |
| Text format (`toText` / `ofText?`) | Tested | `Tests.lean`, `tests/diff_name.py` |
| Message owner-name walker | Tested | `Tests.lean`, `tests/diff_message.py` |

## Pointer policy

The decoder (`go` in `DnsCompress/Codec.lean`) tracks `start`, the starting offset of the current label run, and requires every compression pointer target `t` to satisfy `t < start`. Requiring only `t < pointer_offset` would allow a label run that walks forward into its own pointer to loop indefinitely. Rejecting `t >= start` eliminates cycles and forward pointers and gives the lexicographic termination measure `(start, buf.size - p)`. Some decoders accept forward pointers, so this rule is stricter than the wording of RFC 1035.

## Trusted base

Proofs are checked by the Lean 4 kernel (`v4.36.0`) and depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean's compiler, C code generator, and runtime are not verified. The formal specifications reflect my reading of RFC 1035 §4.1.4. `Text.lean`, `Message.lean`, and `Main.lean` are unverified; tests provide evidence on sampled inputs and are not proofs.

## Not covered

- Compressing encoder (`encodeName` emits uncompressed wire format only)
- Names embedded inside RR RDATA (only owner names are decoded)
- EDNS0 / OPT records and extended label types (`0x40`, `0x80`)
- Case-insensitive DNS name comparison
- Structured error reasons (failures return `none` / `ERR`)
- Performance tuning

## Related work

- P. Mockapetris, *Domain Names - Implementation and Specification*, RFC 1035, §4.1.4 ("Message compression"), November 1987 (<https://www.rfc-editor.org/rfc/rfc1035>).
- Bob Halley, *dnspython* (<https://github.com/rthalley/dnspython>).
