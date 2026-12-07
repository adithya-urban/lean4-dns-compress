import DnsCompress.Name

namespace DnsCompress

def encodeLabel (l : Label) : Option (List UInt8) :=
  if 0 < l.length && l.length ≤ 63 then some (UInt8.ofNat l.length :: l) else none

def encodeLabels : DomainName → Option (List UInt8)
  | [] => some []
  | l :: rest => do
    let enc ← encodeLabel l
    let restEnc ← encodeLabels rest
    pure (enc ++ restEnc)

def encodeName (n : DomainName) : Option (List UInt8) :=
  if wireLen n ≤ 255 then
    match encodeLabels n with
    | some bs => some (bs ++ [0])
    | none => none
  else none

def byteAt (buf : ByteArray) (i : Nat) : Option UInt8 := buf[i]?

def readBytes (buf : ByteArray) (p : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | k + 1 => do
    let b ← byteAt buf p
    let rest ← readBytes buf (p + 1) k
    pure (b :: rest)

-- Pointer targets must be strictly less than `start`, the start of the current
-- label run, and any target label run must stay strictly below `limit` (which is
-- tightened to `Nat.min limit start` on each jump, matching dnspython's `restrict_end`).
-- This rejects cycles, forward pointers, and target overlaps with earlier runs,
-- and provides the lexicographic termination measure below.
def go (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (endOff : Option Nat) : Option (DomainName × Nat) :=
  if p < limit then
    match _h : byteAt buf p with
    | none => none
    | some b =>
      let v := b.toNat
      if v = 0 then some (acc.reverse, endOff.getD (p + 1))
      else if v < 64 then
        if total + 1 + v + 1 > 255 then none
        else if p + 1 + v > limit then none
        else match readBytes buf (p + 1) v with
          | none => none
          | some l => go buf limit start (p + 1 + v) (total + 1 + v) (l :: acc) endOff
      else if v ≥ 192 then
        if p + 1 < limit then
          match byteAt buf (p + 1) with
          | none => none
          | some b2 =>
            let t := (v - 192) * 256 + b2.toNat
            if t < start then
              go buf (Nat.min limit start) t t total acc (some (endOff.getD (p + 2)))
            else none
        else none
      else none
  else none
termination_by (start, buf.size - p)
decreasing_by
  · have hp : p < buf.size := by
      unfold byteAt at _h
      rw [getElem?_eq_some_iff] at _h
      exact _h.1
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by assumption)

def decodeName (buf : ByteArray) (off : Nat) : Option (DomainName × Nat) :=
  go buf buf.size off off 0 [] none

end DnsCompress
