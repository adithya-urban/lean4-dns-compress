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

private theorem byteAt_list (xs : List UInt8) (i : Nat) :
    byteAt ⟨xs.toArray⟩ i = xs[i]? := by
  unfold byteAt
  exact List.getElem?_toArray

private theorem uint8_ofNat_toNat (k : Nat) (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt hk

private theorem readBytes_slice (pre bs suf : List UInt8) :
    readBytes ⟨(pre ++ bs ++ suf).toArray⟩ pre.length bs.length = some bs := by
  induction bs generalizing pre with
  | nil => simp [readBytes]
  | cons b bs ih =>
    simp only [List.length_cons, readBytes, bind, Option.bind]
    have hbyte : byteAt ⟨(pre ++ (b :: bs) ++ suf).toArray⟩ pre.length = some b := by
      rw [byteAt_list, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hbyte]
    have hrest := ih (pre ++ [b])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at hrest
    simp only [List.append_assoc, List.cons_append] at hrest ⊢
    rw [hrest]
    rfl

private theorem go_encode (n : DomainName) (start : Nat) (pre suf : List UInt8)
    (acc : List Label) (total : Nat)
    (hn : ∀ l ∈ n, LabelOk l)
    (htot : total = sumLens acc)
    (hbound : total + wireLen n ≤ 255) :
    go ⟨(pre ++ encodeName n ++ suf).toArray⟩ start pre.length total acc none =
      some (acc.reverse ++ n, pre.length + (encodeName n).length) := by
  induction n generalizing pre acc total with
  | nil =>
    unfold go
    have hb : byteAt ⟨(pre ++ encodeName [] ++ suf).toArray⟩ pre.length = some 0 := by
      rw [byteAt_list, encodeName, List.flatMap_nil, List.nil_append, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b hb'
      rw [hb] at hb'
      cases hb'
      simp [encodeName, Option.getD]
  | cons l rest ih =>
    have hlab : LabelOk l := hn l List.mem_cons_self
    rcases hlab with ⟨hl_pos, hl_le⟩
    have hrest : ∀ x ∈ rest, LabelOk x := fun x hx => hn x (List.mem_cons_of_mem l hx)
    have hv : (UInt8.ofNat l.length).toNat = l.length :=
      uint8_ofNat_toNat l.length (by omega)
    have hwire_rest : 1 ≤ wireLen rest := by unfold wireLen; omega
    have hwire_cons : wireLen (l :: rest) = 1 + l.length + wireLen rest := by
      unfold wireLen sumLens
      simp
      omega
    have hb : byteAt ⟨(pre ++ encodeName (l :: rest) ++ suf).toArray⟩ pre.length =
        some (UInt8.ofNat l.length) := by
      rw [byteAt_list, encodeName, List.flatMap_cons, encodeLabel, List.append_assoc,
        List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hread : readBytes ⟨(pre ++ encodeName (l :: rest) ++ suf).toArray⟩
        (pre.length + 1) (UInt8.ofNat l.length).toNat = some l := by
      rw [hv]
      have hbuf : pre ++ encodeName (l :: rest) ++ suf =
          (pre ++ [UInt8.ofNat l.length]) ++ l ++ (encodeName rest ++ suf) := by
        simp [encodeName, encodeLabel, List.append_assoc]
      have hlen : (pre ++ [UInt8.ofNat l.length]).length = pre.length + 1 := by simp
      rw [hbuf, ← hlen]
      exact readBytes_slice (pre ++ [UInt8.ofNat l.length]) l (encodeName rest ++ suf)
    unfold go
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b hb'
      rw [hb] at hb'
      cases hb'
      have hv0 : ¬(UInt8.ofNat l.length).toNat = 0 := by omega
      have hv64 : (UInt8.ofNat l.length).toNat < 64 := by omega
      have hgt : ¬total + 1 + (UInt8.ofNat l.length).toNat + 1 > 255 := by omega
      simp only [hv0, hv64, hgt, hread, ↓reduceIte]
      rw [hv]
      let pre' := pre ++ encodeLabel l
      have hpre' : pre'.length = pre.length + 1 + l.length := by
        simp [pre', encodeLabel]
        omega
      have hbuf' : pre ++ encodeName (l :: rest) ++ suf = pre' ++ encodeName rest ++ suf := by
        simp [pre', encodeName, List.append_assoc]
      rw [← hpre', hbuf']
      have hstep := ih pre' (l :: acc) (total + 1 + l.length) hrest
        (by simp [sumLens, htot]; omega) (by omega)
      rw [hstep]
      simp [pre', encodeName, encodeLabel, List.append_assoc]
      omega

theorem roundtrip (n : DomainName) (h : Valid n) (pre suf : List UInt8) :
    decodeName ⟨(pre ++ encodeName n ++ suf).toArray⟩ pre.length =
      some (n, pre.length + (encodeName n).length) := by
  unfold decodeName
  simpa using go_encode n pre.length pre suf [] 0 h.1 rfl (by simpa using h.2)

#print axioms byteAt_lt
#print axioms decode_oob
#print axioms decode_valid
#print axioms decode_end_le
#print axioms roundtrip

end DnsCompress
