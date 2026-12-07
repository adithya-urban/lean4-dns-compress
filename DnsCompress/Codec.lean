/-
Wire-format domain name encoder and total backward-pointer decoder.
Enforces RFC 1035 label/wire length limits, backward-only pointers (`t < start`),
and target non-overlap (`limit` tightened to `Nat.min limit start`).
Does not emit compression pointers, allow forward pointers, or parse RR RDATA.
-/

import DnsCompress.Name

namespace DnsCompress

def encodeLabel (l : Label) : Option (List UInt8) :=
  if 0 < l.length && l.length ≤ 63 then some (UInt8.ofNat l.length :: l) else none

private def encodeLabelsAux (acc : List UInt8) : DomainName → Option (List UInt8)
  | [] => some acc.reverse
  | l :: rest => do
    let enc ← encodeLabel l
    encodeLabelsAux (enc.reverseAux acc) rest

private theorem encodeLabelsAux_append (acc : List UInt8) (ls : DomainName) :
    encodeLabelsAux acc ls = (encodeLabelsAux [] ls).map (acc.reverse ++ ·) := by
  induction ls generalizing acc with
  | nil => simp [encodeLabelsAux]
  | cons l rest ih =>
    simp only [encodeLabelsAux, bind, Option.bind]
    cases encodeLabel l with
    | none => rfl
    | some enc =>
      simp only
      rw [ih (enc.reverseAux acc), ih (enc.reverseAux [])]
      cases encodeLabelsAux [] rest with
      | none => rfl
      | some res => simp [List.reverseAux_eq, List.append_assoc]

def encodeLabels (n : DomainName) : Option (List UInt8) :=
  encodeLabelsAux [] n

theorem encodeLabels_nil : encodeLabels [] = some [] := rfl

theorem encodeLabels_cons (l : Label) (rest : DomainName) :
    encodeLabels (l :: rest) = (do
      let enc ← encodeLabel l
      let restEnc ← encodeLabels rest
      pure (enc ++ restEnc)) := by
  conv => lhs; unfold encodeLabels encodeLabelsAux
  simp only [bind, Option.bind]
  cases encodeLabel l with
  | none => rfl
  | some enc =>
    simp only
    rw [encodeLabelsAux_append (enc.reverseAux []) rest]
    change Option.map (fun x => (enc.reverseAux []).reverse ++ x) (encodeLabels rest) = _
    cases encodeLabels rest with
    | none => rfl
    | some res => simp [List.reverseAux_eq]

/-- Encode a valid domain name into uncompressed root-terminated wire bytes. -/
def encodeName (n : DomainName) : Option (List UInt8) :=
  if wireLen n ≤ 255 then
    match encodeLabels n with
    | some bs => some (bs ++ [0])
    | none => none
  else none

-- Use `buf[i]?` for O(1) byte access; `buf.data[i]?` copies the whole ByteArray per read.
def byteAt (buf : ByteArray) (i : Nat) : Option UInt8 := buf[i]?

private def readBytesAux (buf : ByteArray) (p : Nat) (acc : List UInt8) :
    Nat → Option (List UInt8)
  | 0 => some acc.reverse
  | k + 1 => do
    let b ← byteAt buf p
    readBytesAux buf (p + 1) (b :: acc) k

private theorem readBytesAux_append (buf : ByteArray) (p : Nat) (acc : List UInt8) (k : Nat) :
    readBytesAux buf p acc k = (readBytesAux buf p [] k).map (acc.reverse ++ ·) := by
  induction k generalizing p acc with
  | zero => simp [readBytesAux]
  | succ k ih =>
    simp only [readBytesAux, bind, Option.bind]
    cases byteAt buf p with
    | none => rfl
    | some b =>
      simp only
      rw [ih (p + 1) (b :: acc), ih (p + 1) [b]]
      cases readBytesAux buf (p + 1) [] k with
      | none => rfl
      | some rest => simp [List.append_assoc]

def readBytes (buf : ByteArray) (p k : Nat) : Option (List UInt8) :=
  readBytesAux buf p [] k

theorem readBytes_zero (buf : ByteArray) (p : Nat) : readBytes buf p 0 = some [] := rfl

theorem readBytes_succ (buf : ByteArray) (p k : Nat) :
    readBytes buf p (k + 1) = (do
      let b ← byteAt buf p
      let rest ← readBytes buf (p + 1) k
      pure (b :: rest)) := by
  conv => lhs; unfold readBytes readBytesAux
  simp only [bind, Option.bind]
  cases byteAt buf p with
  | none => rfl
  | some b =>
    simp only
    rw [readBytesAux_append buf (p + 1) [b] k]
    change Option.map (fun x => [b].reverse ++ x) (readBytes buf (p + 1) k) = _
    cases readBytes buf (p + 1) k with
    | none => rfl
    | some rest => simp

-- `start` is the start offset of the current label run. Requiring every pointer
-- target `t < start` (not merely `t < p`) rejects cycles, forward pointers, and
-- jumps back into the current label run, giving the lexicographic measure `(start, buf.size - p)`.
-- Tightening `limit` to `Nat.min limit start` prevents a target run from overlapping earlier segments.
/-- Tail-recursive wire-name decoder; `acc` stores labels in reverse for O(1) prepending. -/
def go (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (endOff : Option Nat) : Option (DomainName × Nat) :=
  if p < limit then
    match _h : byteAt buf p with
    | none => none
    | some b =>
      let v := b.toNat
      if v = 0 then some (acc.reverse, endOff.getD (p + 1))
      else if v < 64 then
        -- Reserve `+ 1` for the mandatory trailing root byte so `acc` stays bounded below 255 bytes.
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

/-- Decode a compressed or uncompressed domain name starting at byte offset `off`. -/
def decodeName (buf : ByteArray) (off : Nat) : Option (DomainName × Nat) :=
  go buf buf.size off off 0 [] none

end DnsCompress
