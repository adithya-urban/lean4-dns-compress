import DnsCompress.Name
import DnsCompress.Codec

namespace DnsCompress

theorem byteAt_lt (buf : ByteArray) (i : Nat) (b : UInt8) :
    byteAt buf i = some b → i < buf.size := by
  intro h
  unfold byteAt at h
  rw [Array.getElem?_eq_some_iff] at h
  exact h.1

theorem decode_oob (buf : ByteArray) (off : Nat) :
    buf.size ≤ off → decodeName buf off = none := by
  intro h
  unfold decodeName
  unfold go
  have hnone : byteAt buf off = none := by
    unfold byteAt
    rw [Array.getElem?_eq_none_iff]
    exact h
  split
  · rfl
  · rename_i b hb
    rw [hnone] at hb
    contradiction

private theorem readBytes_length (buf : ByteArray) (p k : Nat) (ls : List UInt8) :
    readBytes buf p k = some ls → ls.length = k := by
  induction k generalizing p ls with
  | zero =>
    intro h
    simp [readBytes] at h
    subst h
    rfl
  | succ k ih =>
    intro h
    simp only [readBytes, bind, Option.bind] at h
    cases hb : byteAt buf p with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      cases hr : readBytes buf (p + 1) k with
      | none => simp [hr] at h
      | some rest =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        simp [ih (p + 1) rest hr]

private theorem sumLens_reverse (n : DomainName) : sumLens n.reverse = sumLens n := by
  unfold sumLens
  rw [List.map_reverse, List.sum_reverse]

private theorem go_valid (buf : ByteArray) (start p total : Nat) (acc : List Label)
    (endOff : Option Nat) (n : DomainName) (e : Nat)
    (htot : total = sumLens acc)
    (hacc : ∀ l ∈ acc, LabelOk l)
    (hbound : total + 1 ≤ 255)
    (hgo : go buf start p total acc endOff = some (n, e)) : Valid n := by
  fun_induction go buf start p total acc endOff
  · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, _⟩
    refine ⟨?_, ?_⟩
    · intro l hl
      exact hacc l (List.mem_reverse.mp hl)
    · unfold wireLen
      rw [sumLens_reverse]
      omega
  · contradiction
  · contradiction
  · rename_i b _ v hv0 hv64 hgt l hread ih
    have hlen : l.length = v := readBytes_length buf _ v l hread
    have hlab : LabelOk l := ⟨by omega, by omega⟩
    apply ih
    · simp [sumLens, htot, hlen]
      omega
    · intro x hx
      cases hx with
      | head => exact hlab
      | tail _ hmem => exact hacc x hmem
    · omega
    · exact hgo
  · contradiction
  · rename_i ih
    exact ih htot hacc hbound hgo
  · contradiction
  · contradiction

theorem decode_valid (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → Valid n := by
  intro h
  exact go_valid buf off off 0 [] none n e rfl (fun _ hl => nomatch hl) (by omega) h

private theorem getD_le (endOff : Option Nat) (q bound : Nat)
    (hend : ∀ x, endOff = some x → x ≤ bound) (hq : q ≤ bound) :
    endOff.getD q ≤ bound := by
  cases endOff with
  | none => exact hq
  | some x => exact hend x rfl

private theorem go_end_le (buf : ByteArray) (start p total : Nat) (acc : List Label)
    (endOff : Option Nat) (n : DomainName) (e : Nat)
    (hend : ∀ x, endOff = some x → x ≤ buf.size)
    (hgo : go buf start p total acc endOff = some (n, e)) : e ≤ buf.size := by
  fun_induction go buf start p total acc endOff
  · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨_, rfl⟩
    have hp := byteAt_lt buf _ _ ‹byteAt buf _ = some _›
    exact getD_le _ _ _ hend (by omega)
  · contradiction
  · contradiction
  · rename_i ih
    exact ih hend hgo
  · contradiction
  · rename_i ih
    apply ih _ hgo
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    have hp := byteAt_lt buf _ _ ‹byteAt buf (_ + 1) = some _›
    exact getD_le _ _ _ hend (by omega)
  · contradiction
  · contradiction

theorem decode_end_le (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → e ≤ buf.size := by
  intro h
  exact go_end_le buf off off 0 [] none n e (fun _ hx => nomatch hx) h

#print axioms byteAt_lt
#print axioms decode_oob
#print axioms decode_valid
#print axioms decode_end_le

end DnsCompress
