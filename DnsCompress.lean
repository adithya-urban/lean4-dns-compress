/-
Umbrella module exporting the DNS codec, message walker, CLI helpers, and proofs.
Excludes `Audit`, `Main`, and `Tests` so running executables does not emit `#print axioms` diagnostics.
-/

import DnsCompress.Name
import DnsCompress.Codec
import DnsCompress.Proofs
import DnsCompress.Text
import DnsCompress.Message
import DnsCompress.MessageProofs
import DnsCompress.Cli
