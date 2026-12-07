/-
Standalone `#print axioms` check run by CI (`lake env lean Audit.lean`).
Prints `#print axioms` for every public theorem in `Proofs` and `MessageProofs`.
Intentionally excluded from `DnsCompress.lean` so `lake exe dnscompress` emits nothing on stderr.
-/

import DnsCompress.Proofs
import DnsCompress.MessageProofs

#print axioms DnsCompress.isValidBool_iff_Valid
#print axioms DnsCompress.encodeLabel_none_of_invalid
#print axioms DnsCompress.encodeName_none_of_invalid
#print axioms DnsCompress.encodeName_valid
#print axioms DnsCompress.encodeName_complete
#print axioms DnsCompress.encodeName_isSome_iff_Valid
#print axioms DnsCompress.encodeName_injective
#print axioms DnsCompress.byteAt_lt
#print axioms DnsCompress.decode_oob
#print axioms DnsCompress.decode_valid
#print axioms DnsCompress.decode_end_le
#print axioms DnsCompress.decode_off_lt_end
#print axioms DnsCompress.decode_none_of_reserved
#print axioms DnsCompress.roundtrip
#print axioms DnsCompress.pointer_expand
#print axioms DnsCompress.decodeName_iff_Decodes

#print axioms DnsCompress.CacheValid
#print axioms DnsCompress.decodeNameCached_sound_complete
#print axioms DnsCompress.parseMessage_iff_ValidMessage
#print axioms DnsCompress.parseMessage_valid_names
#print axioms DnsCompress.parseMessage_rtypes_rclasses_lt
#print axioms DnsCompress.parseMessage_header_too_short
#print axioms DnsCompress.parseMessage_trailing_bytes
#print axioms DnsCompress.parseMessage_truncated
