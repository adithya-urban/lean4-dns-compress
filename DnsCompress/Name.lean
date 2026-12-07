/-
Domain name types (`Label`, `DomainName`) and RFC 1035 length predicates.
Defines label length bounds (1..63) and total wire length limits (<= 255).
Does not perform wire encoding, wire decoding, or presentation-text escaping.
-/

namespace DnsCompress

abbrev Label := List UInt8
abbrev DomainName := List Label

/-- RFC 1035 label length invariant: 1 to 63 octets. -/
def LabelOk (l : Label) : Prop := 0 < l.length ∧ l.length ≤ 63

def sumLens (n : DomainName) : Nat := (n.map (fun l => 1 + l.length)).sum

/-- Total uncompressed wire length in octets, including the trailing root byte. -/
def wireLen (n : DomainName) : Nat := 1 + sumLens n

/-- RFC 1035 domain name validity: every label is 1..63 bytes and `wireLen ≤ 255`. -/
def Valid (n : DomainName) : Prop := (∀ l ∈ n, LabelOk l) ∧ wireLen n ≤ 255

def isValidBool (n : DomainName) : Bool :=
  n.all (fun l => 0 < l.length && l.length ≤ 63) && wireLen n ≤ 255

end DnsCompress
