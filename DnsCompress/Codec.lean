import DnsCompress.Name

namespace DnsCompress

def encodeLabel (l : Label) : List UInt8 := UInt8.ofNat l.length :: l

def encodeName (n : DomainName) : List UInt8 := n.flatMap encodeLabel ++ [0]

def byteAt (buf : ByteArray) (i : Nat) : Option UInt8 := buf.data[i]?

def readBytes (buf : ByteArray) (p : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | k + 1 => do
    let b ← byteAt buf p
    let rest ← readBytes buf (p + 1) k
    pure (b :: rest)

-- Pointer targets must be strictly less than `start`, the start of the current
-- label run. This rejects cycles and forward pointers (stricter than RFC 1035
-- wording) and provides the lexicographic termination measure below.
def go (buf : ByteArray) (start p total : Nat) (acc : List Label)
    (endOff : Option Nat) : Option (DomainName × Nat) :=
  match _h : byteAt buf p with
  | none => none
  | some b =>
    let v := b.toNat
    if v = 0 then some (acc.reverse, endOff.getD (p + 1))
    else if v < 64 then
      if total + 1 + v + 1 > 255 then none
      else match readBytes buf (p + 1) v with
        | none => none
        | some l => go buf start (p + 1 + v) (total + 1 + v) (l :: acc) endOff
    else if v ≥ 192 then
      match byteAt buf (p + 1) with
      | none => none
      | some b2 =>
        let t := (v - 192) * 256 + b2.toNat
        if t < start then go buf t t total acc (some (endOff.getD (p + 2))) else none
    else none
termination_by (start, buf.size - p)
decreasing_by
  · have hp : p < buf.size := by
      unfold byteAt at _h
      rw [Array.getElem?_eq_some_iff] at _h
      exact _h.1
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by assumption)

def decodeName (buf : ByteArray) (off : Nat) : Option (DomainName × Nat) :=
  go buf off off 0 [] none

end DnsCompress
