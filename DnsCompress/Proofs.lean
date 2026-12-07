/-
Core wire-format domain name proofs (`decodeName`, `encodeName`, `DecodesAt`).
Establishes bounds safety, output validity, uncompressed round-trip, pointer expansion,
and exact equivalence between `decodeName` and the relational spec `Decodes`.
Does not verify presentation-text escaping (`Text.lean`), message walking (`Message.lean`), or CLI I/O.
-/

import DnsCompress.Name
import DnsCompress.Codec

namespace DnsCompress

/-- A successful byte read implies the index is within the buffer bounds. -/
theorem byteAt_lt (buf : ByteArray) (i : Nat) (b : UInt8) :
    byteAt buf i = some b → i < buf.size := by
  intro h
  unfold byteAt at h
  rw [getElem?_eq_some_iff] at h
  exact h.1

theorem isValidBool_iff_Valid (n : DomainName) :
    isValidBool n = true ↔ Valid n := by
  unfold isValidBool Valid LabelOk
  simp [List.all_eq_true, Bool.and_eq_true]

theorem encodeLabel_none_of_invalid (l : Label) :
    ¬ LabelOk l → encodeLabel l = none := by
  intro h
  unfold encodeLabel LabelOk at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · exfalso; apply h; omega
  · rfl

-- Induction on `ls` generalizing `enc`; splits on `encodeLabel l` and `encodeLabels rest`
-- to extract `LabelOk` for each label and the concatenated uncompressed wire bytes.
private theorem encodeLabels_some_ok_and_bytes (ls : DomainName) (enc : List UInt8) :
    encodeLabels ls = some enc →
    (∀ l ∈ ls, LabelOk l) ∧ enc = ls.flatMap (fun l => UInt8.ofNat l.length :: l) := by
  induction ls generalizing enc with
  | nil =>
    intro h
    simp only [encodeLabels_nil, Option.some.injEq] at h
    subst h
    constructor
    · intro x hx; cases hx
    · rfl
  | cons l rest ih =>
    intro h
    rw [encodeLabels_cons] at h
    simp only [bind, Option.bind] at h
    cases hl : encodeLabel l with
    | none => simp [hl] at h
    | some el =>
      simp only [hl] at h
      cases hr : encodeLabels rest with
      | none => simp [hr] at h
      | some er =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        unfold encodeLabel at hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        split at hl
        · next hok =>
          simp only [Option.some.injEq] at hl
          subst hl
          rcases ih er hr with ⟨hrest, rfl⟩
          refine ⟨?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact hok
            | tail _ hmem => exact hrest x hmem
          · simp [List.flatMap_cons]
        · contradiction

theorem encodeName_none_of_invalid (n : DomainName) :
    ¬ Valid n → encodeName n = none := by
  intro h
  unfold encodeName
  by_cases hw : wireLen n ≤ 255
  · simp only [hw, ↓reduceIte]
    cases henc : encodeLabels n with
    | none => rfl
    | some bs =>
      have hlabs := (encodeLabels_some_ok_and_bytes n bs henc).1
      exact absurd ⟨hlabs, hw⟩ h
  · simp [hw]

theorem encodeName_valid (n : DomainName) (bs : List UInt8) :
    encodeName n = some bs → Valid n := by
  intro h
  unfold encodeName at h
  by_cases hw : wireLen n ≤ 255
  · simp only [hw, ↓reduceIte] at h
    cases henc : encodeLabels n with
    | none => simp [henc] at h
    | some enc => exact ⟨(encodeLabels_some_ok_and_bytes n enc henc).1, hw⟩
  · simp [hw] at h

/-- Decoding at or past the end of the buffer always returns `none`. -/
theorem decode_oob (buf : ByteArray) (off : Nat) :
    buf.size ≤ off → decodeName buf off = none := by
  intro h
  unfold decodeName go
  have hnot : ¬ off < buf.size := by omega
  simp [hnot]

theorem readBytes_length (buf : ByteArray) (p k : Nat) (ls : List UInt8) :
    readBytes buf p k = some ls → ls.length = k := by
  induction k generalizing p ls with
  | zero =>
    intro h
    simp [readBytes_zero] at h
    subst h
    rfl
  | succ k ih =>
    intro h
    rw [readBytes_succ] at h
    simp only [bind, Option.bind] at h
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

theorem sumLens_reverse (n : DomainName) : sumLens n.reverse = sumLens n := by
  unfold sumLens
  rw [List.map_reverse, List.sum_reverse]

-- Functional induction on `go` preserving `total = sumLens acc`, `LabelOk` on `acc`,
-- and `total + 1 ≤ 255`; all six `none` branches close by contradiction.
theorem go_valid (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (endOff : Option Nat) (n : DomainName) (e : Nat)
    (htot : total = sumLens acc)
    (hacc : ∀ l ∈ acc, LabelOk l)
    (hbound : total + 1 ≤ 255)
    (hgo : go buf limit start p total acc endOff = some (n, e)) : Valid n := by
  fun_induction go buf limit start p total acc endOff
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
  · contradiction
  · rename_i b _ v hv0 hv64 hgt hplim l hread ih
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
  · cases hgo
  · cases hgo
  · cases hgo
  · cases hgo

/-- Any domain name returned by `decodeName` satisfies `Valid`. -/
theorem decode_valid (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → Valid n := by
  intro h
  exact go_valid buf buf.size off off 0 [] none n e rfl (fun _ hl => nomatch hl) (by omega) h

private theorem option_getD_le (endOff : Option Nat) (q bound : Nat)
    (hend : ∀ x, endOff = some x → x ≤ bound) (hq : q ≤ bound) :
    endOff.getD q ≤ bound := by
  cases endOff with
  | none => exact hq
  | some x => exact hend x rfl

-- Functional induction on `go` carrying `limit ≤ buf.size` and `endOff ≤ buf.size`;
-- each terminating step uses `byteAt_lt` to bound `p + 1` or `p + 2` by `buf.size`.
private theorem go_end_le (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (endOff : Option Nat) (n : DomainName) (e : Nat)
    (hlim : limit ≤ buf.size)
    (hend : ∀ x, endOff = some x → x ≤ buf.size)
    (hgo : go buf limit start p total acc endOff = some (n, e)) : e ≤ buf.size := by
  fun_induction go buf limit start p total acc endOff
  · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨_, rfl⟩
    have hp := byteAt_lt buf _ _ ‹byteAt buf _ = some _›
    exact option_getD_le _ _ _ hend (by omega)
  · contradiction
  · contradiction
  · contradiction
  · rename_i ih
    exact ih hlim hend hgo
  · contradiction
  · rename_i ih
    apply ih (Nat.le_trans (Nat.min_le_left _ _) hlim) _ hgo
    intro x hx
    simp only [Option.some.injEq] at hx
    subst hx
    have hp := byteAt_lt buf _ _ ‹byteAt buf (_ + 1) = some _›
    exact option_getD_le _ _ _ hend (by omega)
  · cases hgo
  · cases hgo
  · cases hgo
  · cases hgo

/-- Any consumed end offset returned by `decodeName` is at most `buf.size`. -/
theorem decode_end_le (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → e ≤ buf.size := by
  intro h
  exact go_end_le buf buf.size off off 0 [] none n e (Nat.le_refl _) (fun _ hx => nomatch hx) h

private theorem byteAt_mk_list (xs : List UInt8) (i : Nat) :
    byteAt ⟨xs.toArray⟩ i = xs[i]? := by
  unfold byteAt
  by_cases h : i < xs.length
  · have h' : i < (ByteArray.mk xs.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem?_pos (ByteArray.mk xs.toArray) i h', getElem?_pos xs i h]
    rfl
  · have h' : ¬ i < (ByteArray.mk xs.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem?_neg (ByteArray.mk xs.toArray) i h', getElem?_neg xs i h]

theorem uint8_ofNat_toNat (k : Nat) (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt hk

private theorem readBytes_slice (pre bs suf : List UInt8) :
    readBytes ⟨(pre ++ bs ++ suf).toArray⟩ pre.length bs.length = some bs := by
  induction bs generalizing pre with
  | nil => simp [readBytes_zero]
  | cons b bs ih =>
    simp only [List.length_cons, readBytes_succ, bind, Option.bind]
    have hbyte : byteAt ⟨(pre ++ (b :: bs) ++ suf).toArray⟩ pre.length = some b := by
      rw [byteAt_mk_list, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hbyte]
    have hrest := ih (pre ++ [b])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at hrest
    simp only [List.append_assoc, List.cons_append] at hrest ⊢
    rw [hrest]
    rfl

private def encodeNameRaw (n : DomainName) : List UInt8 :=
  (n.flatMap (fun l => UInt8.ofNat l.length :: l)) ++ [0]

private theorem encodeName_some_valid_and_bytes (n : DomainName) (bs : List UInt8) :
    encodeName n = some bs → Valid n ∧ bs = encodeNameRaw n := by
  intro h
  unfold encodeName at h
  by_cases hw : wireLen n ≤ 255
  · simp only [hw, ↓reduceIte] at h
    cases henc : encodeLabels n with
    | none => simp [henc] at h
    | some enc =>
      simp only [henc, Option.some.injEq] at h
      rcases encodeLabels_some_ok_and_bytes n enc henc with ⟨hlabs, rfl⟩
      exact ⟨⟨hlabs, hw⟩, h.symm⟩
  · simp [hw] at h

private theorem encodeNameRaw_length (n : DomainName) :
    (encodeNameRaw n).length = wireLen n := by
  induction n with
  | nil => simp [encodeNameRaw, wireLen, sumLens]
  | cons l rest ih =>
    simp only [encodeNameRaw, List.flatMap_cons, List.append_assoc, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    unfold wireLen sumLens at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

-- Induction on `n` generalizing `pre`, `acc`, and `total` so each label step can extend
-- `pre` by the label's wire bytes and prepend `l` to `acc`.
private theorem go_encodeNameRaw (n : DomainName) (limit start : Nat) (pre suf : List UInt8)
    (acc : List Label) (total : Nat)
    (hn : ∀ l ∈ n, LabelOk l)
    (htot : total = sumLens acc)
    (hbound : total + wireLen n ≤ 255)
    (hlim : pre.length + wireLen n ≤ limit) :
    go ⟨(pre ++ encodeNameRaw n ++ suf).toArray⟩ limit start pre.length total acc none =
      some (acc.reverse ++ n, pre.length + (encodeNameRaw n).length) := by
  induction n generalizing pre acc total with
  | nil =>
    unfold go
    have hlt : pre.length < limit := by
      have : 1 ≤ wireLen [] := by unfold wireLen; omega
      omega
    have hb : byteAt ⟨(pre ++ encodeNameRaw [] ++ suf).toArray⟩ pre.length = some 0 := by
      rw [byteAt_mk_list, encodeNameRaw, List.flatMap_nil, List.nil_append, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    simp only [hlt, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b hb'
      rw [hb] at hb'
      cases hb'
      simp [encodeNameRaw, Option.getD]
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
    have hlt : pre.length < limit := by omega
    have hb : byteAt ⟨(pre ++ encodeNameRaw (l :: rest) ++ suf).toArray⟩ pre.length =
        some (UInt8.ofNat l.length) := by
      rw [byteAt_mk_list, encodeNameRaw, List.flatMap_cons, List.append_assoc,
        List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hread : readBytes ⟨(pre ++ encodeNameRaw (l :: rest) ++ suf).toArray⟩
        (pre.length + 1) (UInt8.ofNat l.length).toNat = some l := by
      rw [hv]
      have hbuf : pre ++ encodeNameRaw (l :: rest) ++ suf =
          (pre ++ [UInt8.ofNat l.length]) ++ l ++ (encodeNameRaw rest ++ suf) := by
        simp [encodeNameRaw, List.append_assoc]
      have hlen : (pre ++ [UInt8.ofNat l.length]).length = pre.length + 1 := by simp
      rw [hbuf, ← hlen]
      exact readBytes_slice (pre ++ [UInt8.ofNat l.length]) l (encodeNameRaw rest ++ suf)
    unfold go
    simp only [hlt, ↓reduceIte]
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
      have hplim : ¬pre.length + 1 + (UInt8.ofNat l.length).toNat > limit := by omega
      simp only [hv0, hv64, hgt, hplim, hread, ↓reduceIte]
      rw [hv]
      let pre' := pre ++ (UInt8.ofNat l.length :: l)
      have hpre' : pre'.length = pre.length + 1 + l.length := by
        simp [pre']
        omega
      have hbuf' : pre ++ encodeNameRaw (l :: rest) ++ suf = pre' ++ encodeNameRaw rest ++ suf := by
        simp [pre', encodeNameRaw, List.append_assoc]
      rw [← hpre', hbuf']
      have hstep := ih pre' (l :: acc) (total + 1 + l.length) hrest
        (by simp [sumLens, htot]; omega) (by omega) (by omega)
      rw [hstep]
      simp [pre', encodeNameRaw, List.append_assoc]
      omega

/-- Uncompressed encoding and decoding round-trip with arbitrary prefix and suffix bytes. -/
theorem roundtrip (n : DomainName) (bs : List UInt8) (h : encodeName n = some bs)
    (pre suf : List UInt8) :
    decodeName ⟨(pre ++ bs ++ suf).toArray⟩ pre.length =
      some (n, pre.length + bs.length) := by
  rcases encodeName_some_valid_and_bytes n bs h with ⟨hval, rfl⟩
  unfold decodeName
  have hsz : (ByteArray.mk (pre ++ encodeNameRaw n ++ suf).toArray).size =
      pre.length + (encodeNameRaw n).length + suf.length := by
    simp [ByteArray.size]
    omega
  have hlim : pre.length + wireLen n ≤ (ByteArray.mk (pre ++ encodeNameRaw n ++ suf).toArray).size := by
    rw [hsz, encodeNameRaw_length]
    omega
  simpa using go_encodeNameRaw n (ByteArray.mk (pre ++ encodeNameRaw n ++ suf).toArray).size
    pre.length pre suf [] 0 hval.1 rfl (by simpa using hval.2) hlim

theorem sumLens_append (a b : DomainName) :
    sumLens (a ++ b) = sumLens a + sumLens b := by
  unfold sumLens
  rw [List.map_append, List.sum_append]

private theorem go_endOff_some (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (eo : Option Nat) (x : Nat) (n : DomainName) (e : Nat)
    (heo : eo = some x)
    (hgo : go buf limit start p total acc eo = some (n, e)) : e = x := by
  fun_induction go buf limit start p total acc eo
  · contradiction
  · subst heo
    simp only [Option.some.injEq, Prod.mk.injEq, Option.getD_some] at hgo
    exact hgo.2.symm
  · contradiction
  · contradiction
  · contradiction
  · rename_i ih
    exact ih heo hgo
  · contradiction
  · rename_i ih
    apply ih _ hgo
    subst heo
    rfl
  · cases hgo
  · cases hgo
  · cases hgo
  · cases hgo

-- Functional induction on `go` at `(t0, acc0, eo0)` producing the suffix `tail` read from `p` onward.
-- `acc0` and `eo0` are generalized so recursive label steps (`l :: acc0`) and pointer steps
-- (`some (eo0.getD (p' + 2))`) match the induction hypothesis; `eo0 = none ∨ eo1.isSome` prevents
-- dropping an already-latched end offset.
private theorem go_shift_generalized (buf : ByteArray) (limit start p t0 : Nat) (acc0 : List Label)
    (eo0 : Option Nat) (n0 : DomainName) (e0 : Nat)
    (ht0 : t0 = sumLens acc0)
    (hgo : go buf limit start p t0 acc0 eo0 = some (n0, e0)) :
    ∃ tail, n0 = acc0.reverse ++ tail ∧
      ∀ (t1 : Nat) (acc1 : List Label) (eo1 : Option Nat),
        t1 = sumLens acc1 →
        t1 + sumLens tail + 1 ≤ 255 →
        (eo0 = none ∨ eo1.isSome = true) →
        go buf limit start p t1 acc1 eo1 = some (acc1.reverse ++ tail, eo1.getD e0) := by
  fun_induction go buf limit start p t0 acc0 eo0
  · contradiction
  -- Root byte: empty tail, preserve latched end offset or `p + 1`.
  · rename_i hlim b hb v hv0
    simp only [Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, rfl⟩
    refine ⟨[], by simp, ?_⟩
    intro t1 acc1 eo1 _ _ heo
    have hv0' : b.toNat = 0 := hv0
    unfold go
    simp only [hlim, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b' hb'
      rw [hb] at hb'
      cases hb'
      simp only [hv0', ↓reduceIte, List.append_nil, Option.some.injEq, Prod.mk.injEq, true_and]
      rcases heo with rfl | his
      · rfl
      · cases eo1 with
        | none => contradiction
        | some y => rfl
  · contradiction
  · contradiction
  · contradiction
  -- Label step: prepend `l` to the suffix and advance `t1`, `acc1`.
  · rename_i limit' start' p' t0' acc0' eo0' hlim b hb v hv0 hv64 hgt hplim l hread ih
    have hlen : l.length = b.toNat := readBytes_length buf (p' + 1) b.toNat l hread
    have hih := ih (by simp [sumLens, ht0, hlen]; omega) hgo
    rcases hih with ⟨tail', hn0, hstep⟩
    refine ⟨l :: tail', ?_, ?_⟩
    · simp [hn0]
    · intro t1 acc1 eo1 ht1 hbound heo
      have hsum_tail : sumLens (l :: tail') = 1 + b.toNat + sumLens tail' := by
        simp [sumLens, hlen]
      have hv0' : ¬b.toNat = 0 := hv0
      have hv64' : b.toNat < 64 := hv64
      have hgt1 : ¬t1 + 1 + b.toNat + 1 > 255 := by omega
      have hplim' : ¬p' + 1 + b.toNat > limit' := hplim
      have hread' : readBytes buf (p' + 1) b.toNat = some l := hread
      unfold go
      simp only [hlim, ↓reduceIte]
      split
      · rename_i hnone
        rw [hb] at hnone
        contradiction
      · rename_i b' hb'
        rw [hb] at hb'
        cases hb'
        simp only [hv0', hv64', hgt1, hplim', hread', ↓reduceIte]
        have hrec := hstep (t1 + 1 + b.toNat) (l :: acc1) eo1
          (by simp [sumLens, ht1, hlen]; omega) (by omega) heo
        dsimp only [v] at hrec
        simpa [List.append_assoc] using hrec
  · contradiction
  -- Pointer step: latch `eo1.getD (p' + 2)` in the shifted recursive call.
  · rename_i limit' start' p' t0' acc0' eo0' hlim b hb v hv0 hv64 hv192 hplim b2 hb2 t ht ih
    have hih := ih ht0 hgo
    rcases hih with ⟨tail, hn0, hstep⟩
    have he0 : e0 = eo0'.getD (p' + 2) :=
      go_endOff_some buf _ _ _ _ _ (some (eo0'.getD (p' + 2))) _ _ _ rfl hgo
    refine ⟨tail, hn0, ?_⟩
    intro t1 acc1 eo1 ht1 hbound heo
    have hv0' : ¬b.toNat = 0 := hv0
    have hv64' : ¬b.toNat < 64 := hv64
    have hv192' : b.toNat ≥ 192 := hv192
    have ht' : (b.toNat - 192) * 256 + b2.toNat < start' := ht
    unfold go
    simp only [hlim, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b' hb'
      rw [hb] at hb'
      cases hb'
      simp only [hv0', hv64', hv192', hplim, hb2, ht', ↓reduceIte]
      have hrec := hstep t1 acc1 (some (eo1.getD (p' + 2))) ht1 hbound (Or.inr rfl)
      rw [hrec]
      simp only [Option.getD_some, Option.some.injEq, Prod.mk.injEq, true_and]
      rcases heo with rfl | his
      · rw [he0]
        rfl
      · cases eo1 with
        | none => contradiction
        | some y => rfl
  · cases hgo
  · cases hgo
  · cases hgo
  · cases hgo

theorem go_shift (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (endOff : Option Nat) (s : DomainName) (e : Nat)
    (h0 : go buf limit start p 0 [] none = some (s, e))
    (htot : total = sumLens acc)
    (hbound : total + sumLens s + 1 ≤ 255) :
    go buf limit start p total acc endOff = some (acc.reverse ++ s, endOff.getD e) := by
  have hgen := go_shift_generalized buf limit start p 0 [] none s e rfl h0
  rcases hgen with ⟨tail, hs, hstep⟩
  simp only [List.reverse_nil, List.nil_append] at hs
  subst hs
  exact hstep total acc endOff htot hbound (Or.inl rfl)

private theorem readBytes_split (buf : ByteArray) (p : Nat) (a b : List UInt8) :
    readBytes buf p (a.length + b.length) = some (a ++ b) →
    readBytes buf p a.length = some a ∧ readBytes buf (p + a.length) b.length = some b := by
  induction a generalizing p with
  | nil =>
    intro h
    simpa [readBytes_zero] using h
  | cons x xs ih =>
    intro h
    simp only [List.length_cons, Nat.succ_add, readBytes_succ, bind, Option.bind] at h
    cases hb : byteAt buf p with
    | none => simp [hb] at h
    | some x' =>
      simp only [hb] at h
      cases hr : readBytes buf (p + 1) (xs.length + b.length) with
      | none => simp [hr] at h
      | some rest =>
        simp only [hr, pure, Option.some.injEq, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hih := ih (p + 1) hr
        refine ⟨?_, ?_⟩
        · simp [readBytes_succ, hb, hih.1]
        · simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using hih.2

private theorem flatMap_encodeLabel_length (ls : DomainName) :
    (ls.flatMap (fun l => UInt8.ofNat l.length :: l)).length = sumLens ls := by
  induction ls with
  | nil => simp [sumLens]
  | cons l rest ih =>
    simp [sumLens, ih]
    omega

-- Induction on `ls` generalizing `p`, `total`, and `acc`; splits `readBytes` into the next label
-- and remaining bytes via `readBytes_split`, then steps `go` once per label.
private theorem go_consume_labels (buf : ByteArray) (limit start p total : Nat) (acc ls : DomainName)
    (hls : ∀ l ∈ ls, LabelOk l)
    (htot : total = sumLens acc)
    (hbound : total + sumLens ls + 1 ≤ 255)
    (hlim : p + sumLens ls ≤ limit)
    (hread : readBytes buf p (sumLens ls) = some (ls.flatMap (fun l => UInt8.ofNat l.length :: l))) :
    go buf limit start p total acc none =
      go buf limit start (p + sumLens ls) (total + sumLens ls) (ls.reverse ++ acc) none := by
  induction ls generalizing p total acc with
  | nil =>
    simp [sumLens]
  | cons l rest ih =>
    have hlab : LabelOk l := hls l List.mem_cons_self
    rcases hlab with ⟨hl_pos, hl_le⟩
    have hrest : ∀ x ∈ rest, LabelOk x := fun x hx => hls x (List.mem_cons_of_mem l hx)
    have hv : (UInt8.ofNat l.length).toNat = l.length :=
      uint8_ofNat_toNat l.length (by omega)
    have hsum_cons : sumLens (l :: rest) = 1 + l.length + sumLens rest := by
      simp [sumLens]
    have hlen_l : (UInt8.ofNat l.length :: l).length = 1 + l.length := by
      simp
      omega
    have hlen_rest : (rest.flatMap (fun l => UInt8.ofNat l.length :: l)).length = sumLens rest :=
      flatMap_encodeLabel_length rest
    rw [hsum_cons, List.flatMap_cons] at hread
    have hread' : readBytes buf p ((UInt8.ofNat l.length :: l).length +
        (rest.flatMap (fun l => UInt8.ofNat l.length :: l)).length) =
        some ((UInt8.ofNat l.length :: l) ++ rest.flatMap (fun l => UInt8.ofNat l.length :: l)) := by
      rw [hlen_l, hlen_rest]
      exact hread
    have ⟨hhead, htail⟩ := readBytes_split buf p _ _ hread'
    rw [hlen_l, Nat.add_comm 1 l.length] at hhead
    simp only [readBytes_succ, bind, Option.bind] at hhead
    cases hb : byteAt buf p with
    | none => simp [hb] at hhead
    | some b0 =>
      simp only [hb] at hhead
      cases hr : readBytes buf (p + 1) l.length with
      | none => simp [hr] at hhead
      | some l0 =>
        simp only [hr, pure, Option.some.injEq, List.cons.injEq] at hhead
        rcases hhead with ⟨hb0, hl0⟩
        subst hb0
        rw [hl0] at hr
        have hv0 : ¬l.length = 0 := by omega
        have hv64 : l.length < 64 := by omega
        have hlt : p < limit := by omega
        have hgt : ¬total + 1 + l.length + 1 > 255 := by omega
        have hplim : ¬p + 1 + l.length > limit := by omega
        have hgo_step : go buf limit start p total acc none =
            go buf limit start (p + 1 + l.length) (total + 1 + l.length) (l :: acc) none := by
          conv => lhs; unfold go
          simp only [hlt, ↓reduceIte]
          split
          · rename_i hnone
            rw [hb] at hnone
            contradiction
          · rename_i b' hb'
            rw [hb] at hb'
            cases hb'
            simp only [hv, hv0, hv64, hgt, hplim, hr, ↓reduceIte]
        rw [hgo_step]
        have htail' : readBytes buf (p + 1 + l.length) (sumLens rest) =
            some (rest.flatMap (fun l => UInt8.ofNat l.length :: l)) := by
          simpa [hlen_rest, hlen_l, Nat.add_assoc] using htail
        have hstep := ih (p + 1 + l.length) (total + 1 + l.length) (l :: acc) hrest
          (by simp [sumLens, htot]; omega) (by omega) (by omega) htail'
        rw [hstep]
        simp only [hsum_cons, Nat.add_assoc, List.reverse_cons, List.append_assoc,
          List.cons_append, List.nil_append]

/-- Declarative wire-name decoding specification (no hop cap; reserved headers 0x40..0xBF omitted).
    - `root`: `0x00` byte at `p < limit` ends the label run and stops at `p + 1`.
    - `label`: length byte `b` (`0 < b < 64`) at `p < limit` with `b` payload bytes in `p + 1 + b <= limit`, subject to `wireLen <= 255`.
    - `ptr`: `b1 >= 192` + `b2` at `p + 1 < limit` encodes 14-bit target `t < start`, stops at `p + 2`, and tightens `limit` to `Nat.min limit start`. -/
inductive DecodesAt (buf : ByteArray) : Nat → Nat → Nat → DomainName → Nat → Prop where
  | root (limit start p : Nat) :
      p < limit →
      byteAt buf p = some 0 →
      DecodesAt buf limit start p [] (p + 1)
  | label (limit start p : Nat) (b : UInt8) (l : Label) (rest : DomainName) (endOff : Nat) :
      p < limit →
      byteAt buf p = some b →
      0 < b.toNat → b.toNat < 64 →
      p + 1 + b.toNat ≤ limit →
      readBytes buf (p + 1) b.toNat = some l →
      DecodesAt buf limit start (p + 1 + b.toNat) rest endOff →
      wireLen (l :: rest) ≤ 255 →
      DecodesAt buf limit start p (l :: rest) endOff
  | ptr (limit start p : Nat) (b1 b2 : UInt8) (t : Nat) (n : DomainName) (e' : Nat) :
      p + 1 < limit →
      byteAt buf p = some b1 →
      byteAt buf (p + 1) = some b2 →
      b1.toNat ≥ 192 →
      t = (b1.toNat - 192) * 256 + b2.toNat →
      t < start →
      DecodesAt buf (Nat.min limit start) t t n e' →
      DecodesAt buf limit start p n (p + 2)

/-- Relational specification of `decodeName` starting at `off` with initial `limit = buf.size`. -/
def Decodes (buf : ByteArray) (off : Nat) (n : DomainName) (endOff : Nat) : Prop :=
  DecodesAt buf buf.size off off n endOff

theorem decodesAt_p_lt_end (buf : ByteArray) (limit start p : Nat)
    (n : DomainName) (e : Nat) (hdec : DecodesAt buf limit start p n e) : p < e := by
  induction hdec with
  | root => omega
  | label => omega
  | ptr => omega

theorem decodesAt_tighten_limit (buf : ByteArray) (L1 L2 start p : Nat)
    (n : DomainName) (e : Nat)
    (hdec : DecodesAt buf L1 start p n e)
    (hstart : start ≤ L2) (hle : L2 ≤ L1) (he : e ≤ L2) :
    DecodesAt buf L2 start p n e := by
  induction hdec with
  | root L1' start' p' _ hb =>
    exact DecodesAt.root L2 start' p' (by omega) hb
  | label L1' start' p' b l rest endOff _ hb hb0 hb64 _ hread hrest hwire ih =>
    have hp_end := decodesAt_p_lt_end buf L1' start' (p' + 1 + b.toNat) rest endOff hrest
    exact DecodesAt.label L2 start' p' b l rest endOff (by omega) hb hb0 hb64 (by omega)
      hread (ih hstart hle he) hwire
  | ptr L1' start' p' b1 b2 t n e' _ hb1 hb2 hb192 ht ht_lt hsub _ =>
    have hmin : L2.min start' = L1'.min start' := by
      simp only [Nat.min_def]
      split <;> split <;> omega
    refine DecodesAt.ptr L2 start' p' b1 b2 t n e' (by omega) hb1 hb2 hb192 ht ht_lt ?_
    rw [hmin]
    exact hsub

-- Functional induction on `go` extracting the unaccumulated suffix `tail` and outer end offset `e0`.
-- Calls `go_valid` upfront so each `DecodesAt.label` step satisfies `wireLen ≤ 255`.
theorem go_to_DecodesAt (buf : ByteArray) (limit start p total : Nat) (acc : List Label)
    (eo : Option Nat) (n : DomainName) (e : Nat)
    (htot : total = sumLens acc)
    (hacc : ∀ l ∈ acc, LabelOk l)
    (hbound : total + 1 ≤ 255)
    (hgo : go buf limit start p total acc eo = some (n, e)) :
    ∃ tail e0, n = acc.reverse ++ tail ∧ e = eo.getD e0 ∧ DecodesAt buf limit start p tail e0 := by
  have hval : Valid n := go_valid buf limit start p total acc eo n e htot hacc hbound hgo
  fun_induction go buf limit start p total acc eo
  · contradiction
  · rename_i limit' start' p' total' acc' eo' hlim b hb v hv0
    simp only [Option.some.injEq, Prod.mk.injEq] at hgo
    rcases hgo with ⟨rfl, rfl⟩
    have hb0 : b = 0 := UInt8.toNat_inj.mp hv0
    subst hb0
    exact ⟨[], p' + 1, by simp, rfl, DecodesAt.root limit' start' p' hlim hb⟩
  · contradiction
  · contradiction
  · contradiction
  · rename_i limit' start' p' total' acc' eo' hlim b hb v hv0 hv64 hgt hplim l hread ih
    have hlen : l.length = b.toNat := readBytes_length buf (p' + 1) b.toNat l hread
    have hlab : LabelOk l := ⟨by omega, by omega⟩
    have hacc' : ∀ x ∈ l :: acc', LabelOk x := by
      intro x hx
      cases hx with
      | head => exact hlab
      | tail _ hmem => exact hacc x hmem
    have hih := ih (by simp [sumLens, htot, hlen]; omega) hacc' (by omega) hgo
    rcases hih with ⟨rest, e0, hn, he, hdec⟩
    refine ⟨l :: rest, e0, ?_, he, ?_⟩
    · simpa [List.append_assoc] using hn
    · have hwire : wireLen (l :: rest) ≤ 255 := by
        have hvn : wireLen n ≤ 255 := hval.2
        rw [hn] at hvn
        unfold wireLen at hvn ⊢
        rw [sumLens_append, sumLens_reverse] at hvn
        simp only [sumLens, List.map_cons, List.sum_cons] at hvn ⊢
        omega
      exact DecodesAt.label limit' start' p' b l rest e0 hlim hb (by omega) hv64 (by omega) hread hdec hwire
  · contradiction
  · rename_i limit' start' p' total' acc' eo' hlim b hb v hv0 hv64 hv192 hplim b2 hb2 t ht ih
    have hih := ih htot hacc hbound hgo
    rcases hih with ⟨tail, e', hn, he, hdec⟩
    refine ⟨tail, p' + 2, hn, ?_, DecodesAt.ptr limit' start' p' b b2 t tail e' hplim hb hb2 hv192 rfl ht hdec⟩
    simpa using he
  · cases hgo
  · cases hgo
  · cases hgo
  · cases hgo

-- Structural induction on `DecodesAt` generalizing `total`, `acc`, and `eo`, unfolding one `go`
-- step per constructor and threading `acc.reverse` and `eo` through recursive calls.
theorem decodesAt_to_go (buf : ByteArray) (limit start p : Nat) (tail : DomainName) (e0 : Nat)
    (hdec : DecodesAt buf limit start p tail e0) :
    ∀ (total : Nat) (acc : List Label) (eo : Option Nat),
      total = sumLens acc →
      total + wireLen tail ≤ 255 →
      go buf limit start p total acc eo = some (acc.reverse ++ tail, eo.getD e0) := by
  induction hdec with
  | root limit' start' p' hlim hb =>
    intro total acc eo _ _
    unfold go
    simp only [hlim, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b' hb'
      rw [hb] at hb'
      cases hb'
      simp
  | label limit' start' p' b l rest endOff hlim hb hb_pos hb64 hplim hread hrest hwire ih =>
    intro total acc eo htot hbound
    have hlen : l.length = b.toNat := readBytes_length buf (p' + 1) b.toNat l hread
    have hwire_rest : 1 ≤ wireLen rest := by unfold wireLen; omega
    have hwire_cons : wireLen (l :: rest) = 1 + l.length + wireLen rest := by
      unfold wireLen sumLens
      simp
      omega
    have hv0 : ¬b.toNat = 0 := by omega
    have hgt : ¬total + 1 + b.toNat + 1 > 255 := by omega
    have hplim' : ¬p' + 1 + b.toNat > limit' := by omega
    unfold go
    simp only [hlim, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb] at hnone
      contradiction
    · rename_i b' hb'
      rw [hb] at hb'
      cases hb'
      simp only [hv0, hb64, hgt, hplim', hread, ↓reduceIte]
      have hrec := ih (total + 1 + b.toNat) (l :: acc) eo
        (by simp [sumLens, htot, hlen]; omega) (by omega)
      simpa [List.append_assoc] using hrec
  | ptr limit' start' p' b1 b2 t n e' hplim hb1 hb2 hb1_ge ht ht_lt hsub ih =>
    intro total acc eo htot hbound
    have hv0 : ¬b1.toNat = 0 := by omega
    have hv64 : ¬b1.toNat < 64 := by omega
    have hlim : p' < limit' := by omega
    unfold go
    simp only [hlim, ↓reduceIte]
    split
    · rename_i hnone
      rw [hb1] at hnone
      contradiction
    · rename_i b' hb'
      rw [hb1] at hb'
      cases hb'
      simp only [hv0, hv64, hb1_ge, hplim, hb2, ↓reduceIte]
      rw [← ht]
      simp only [ht_lt, ↓reduceIte]
      have hrec := ih total acc (some (eo.getD (p' + 2))) htot hbound
      simpa using hrec

theorem decodesAt_wireLen_le (buf : ByteArray) (limit start p : Nat)
    (n : DomainName) (endOff : Nat) (hdec : DecodesAt buf limit start p n endOff) :
    wireLen n ≤ 255 := by
  induction hdec with
  | root => decide
  | label _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwire _ => exact hwire
  | ptr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Exact equivalence between the total decoder `decodeName` and `Decodes`. -/
theorem decodeName_iff_Decodes (buf : ByteArray) (off : Nat) (n : DomainName) (endOff : Nat) :
    decodeName buf off = some (n, endOff) ↔ Decodes buf off n endOff := by
  constructor
  · intro h
    have hres := go_to_DecodesAt buf buf.size off off 0 [] none n endOff rfl (fun _ hl => nomatch hl) (by omega) h
    rcases hres with ⟨tail, e0, hn, he, hdec⟩
    simp only [List.reverse_nil, List.nil_append] at hn
    simp only [Option.getD_none] at he
    subst hn
    subst he
    exact hdec
  · intro h
    have hwire : wireLen n ≤ 255 := decodesAt_wireLen_le buf buf.size off off n endOff h
    have hgo := decodesAt_to_go buf buf.size off off n endOff h 0 [] none rfl (by omega)
    simpa [decodeName] using hgo

-- Splits the `sumLens ls + 2` read into labels `ls` and the 2-byte pointer, converts
-- `decodeName buf t` to `DecodesAt` tightened to `limit = off` (via `e' ≤ off`), advances
-- `go` over `ls` with `go_consume_labels`, and shifts the target result via `go_shift`.
/-- Decoding a label run followed by a backward non-overlapping pointer concatenates prefix and suffix. -/
theorem pointer_expand
    (buf : ByteArray) (off t : Nat) (ls s : DomainName) (lsEnc : List UInt8) (e' : Nat) :
    encodeLabels ls = some lsEnc →
    t < off →
    t < 16384 →
    readBytes buf off (sumLens ls + 2) =
      some (lsEnc ++ [UInt8.ofNat (192 + t / 256), UInt8.ofNat (t % 256)]) →
    decodeName buf t = some (s, e') →
    e' ≤ off →
    wireLen (ls ++ s) ≤ 255 →
    decodeName buf off = some (ls ++ s, off + sumLens ls + 2) := by
  intro henc ht_lt ht_14 hbytes hdec he'_le hlen
  rcases encodeLabels_some_ok_and_bytes ls lsEnc henc with ⟨hls, rfl⟩
  have hwire : sumLens ls + sumLens s + 1 ≤ 255 := by
    unfold wireLen at hlen
    rw [sumLens_append] at hlen
    omega
  have hlen_enc : (ls.flatMap (fun l => UInt8.ofNat l.length :: l)).length = sumLens ls :=
    flatMap_encodeLabel_length ls
  have hbytes' : readBytes buf off
      ((ls.flatMap (fun l => UInt8.ofNat l.length :: l)).length +
        ([UInt8.ofNat (192 + t / 256), UInt8.ofNat (t % 256)]).length) =
      some (ls.flatMap (fun l => UInt8.ofNat l.length :: l) ++
        [UInt8.ofNat (192 + t / 256), UInt8.ofNat (t % 256)]) := by
    simpa [hlen_enc] using hbytes
  have ⟨hls_bytes, hptr_bytes⟩ := readBytes_split buf off _ _ hbytes'
  rw [hlen_enc] at hls_bytes hptr_bytes
  simp only [List.length_cons, List.length_nil, readBytes_succ, readBytes_zero, bind, Option.bind] at hptr_bytes
  cases hb1 : byteAt buf (off + sumLens ls) with
  | none => simp [hb1] at hptr_bytes
  | some b1 =>
    simp only [hb1] at hptr_bytes
    cases hb2 : byteAt buf (off + sumLens ls + 1) with
    | none => simp [hb2] at hptr_bytes
    | some b2 =>
      simp only [hb2, pure, Option.some.injEq, List.cons.injEq] at hptr_bytes
      rcases hptr_bytes with ⟨hb1_eq, hb2_eq, _⟩
      subst hb1_eq
      subst hb2_eq
      have hptr_lt : off + sumLens ls + 1 < buf.size := byteAt_lt buf _ _ hb2
      have hv1 : (UInt8.ofNat (192 + t / 256)).toNat = 192 + t / 256 :=
        uint8_ofNat_toNat (192 + t / 256) (by omega)
      have hv2 : (UInt8.ofNat (t % 256)).toNat = t % 256 :=
        uint8_ofNat_toNat (t % 256) (by omega)
      have hdec_at : DecodesAt buf buf.size t t s e' :=
        (decodeName_iff_Decodes buf t s e').mp hdec
      have hmin : Nat.min buf.size off = off := Nat.min_eq_right (by omega)
      have hdec_tight : DecodesAt buf (Nat.min buf.size off) t t s e' := by
        rw [hmin]
        exact decodesAt_tighten_limit buf buf.size off t t s e' hdec_at
          (by omega) (by omega) he'_le
      have hwire_s : wireLen s ≤ 255 := decodesAt_wireLen_le buf _ _ _ _ _ hdec_tight
      have hgo_sub : go buf (Nat.min buf.size off) t t 0 [] none = some (s, e') :=
        decodesAt_to_go buf (Nat.min buf.size off) t t s e' hdec_tight 0 [] none rfl (by simpa using hwire_s)
      unfold decodeName
      rw [go_consume_labels buf buf.size off off 0 [] ls hls rfl (by omega) (by omega) hls_bytes]
      simp only [Nat.zero_add, List.append_nil]
      unfold go
      have hlt_lim : off + sumLens ls < buf.size := by omega
      simp only [hlt_lim, ↓reduceIte]
      split
      · rename_i hnone
        rw [hb1] at hnone
        contradiction
      · rename_i b' hb'
        rw [hb1] at hb'
        cases hb'
        have hv0 : ¬(UInt8.ofNat (192 + t / 256)).toNat = 0 := by omega
        have hv64 : ¬(UInt8.ofNat (192 + t / 256)).toNat < 64 := by omega
        have hv192 : (UInt8.ofNat (192 + t / 256)).toNat ≥ 192 := by omega
        simp only [hv0, hv64, hv192, hptr_lt, hb2, ↓reduceIte]
        have ht_eq : ((UInt8.ofNat (192 + t / 256)).toNat - 192) * 256 +
            (UInt8.ofNat (t % 256)).toNat = t := by
          rw [hv1, hv2]
          omega
        rw [ht_eq]
        simp only [ht_lt, ↓reduceIte]
        have hshift := go_shift buf (Nat.min buf.size off) t t (sumLens ls) ls.reverse
          (some (off + sumLens ls + 2)) s e' hgo_sub (by rw [sumLens_reverse]) hwire
        simpa [Nat.add_assoc] using hshift

/-- Every successful `decodeName` strictly advances the consumed end offset (`off < e`). -/
theorem decode_off_lt_end (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → off < e := by
  intro h
  exact decodesAt_p_lt_end buf buf.size off off n e ((decodeName_iff_Decodes buf off n e).mp h)

private theorem encodeLabels_some_of_ok (ls : DomainName) :
    (∀ l ∈ ls, LabelOk l) → ∃ enc, encodeLabels ls = some enc := by
  intro h
  induction ls with
  | nil => exact ⟨[], rfl⟩
  | cons l rest ih =>
    have hlab : LabelOk l := h l List.mem_cons_self
    have hrest : ∀ x ∈ rest, LabelOk x := fun x hx => h x (List.mem_cons_of_mem l hx)
    rcases ih hrest with ⟨er, her⟩
    have hel : encodeLabel l = some (UInt8.ofNat l.length :: l) := by
      unfold encodeLabel
      have h0 : 0 < l.length := hlab.1
      have h63 : l.length ≤ 63 := hlab.2
      simp [h0, h63]
    refine ⟨(UInt8.ofNat l.length :: l) ++ er, ?_⟩
    simp [encodeLabels_cons, hel, her]

theorem encodeName_complete (n : DomainName) :
    Valid n → ∃ bs, encodeName n = some bs := by
  intro ⟨hlabs, hwire⟩
  rcases encodeLabels_some_of_ok n hlabs with ⟨enc, henc⟩
  refine ⟨enc ++ [0], ?_⟩
  simp [encodeName, hwire, henc]

/-- `encodeName` succeeds iff the domain name satisfies `Valid`. -/
theorem encodeName_isSome_iff_Valid (n : DomainName) :
    (encodeName n).isSome = true ↔ Valid n := by
  constructor
  · intro h
    cases henc : encodeName n with
    | none => simp [henc] at h
    | some bs => exact encodeName_valid n bs henc
  · intro h
    rcases encodeName_complete n h with ⟨bs, hbs⟩
    simp [hbs]

/-- `encodeName` is injective on valid domain names. -/
theorem encodeName_injective (n1 n2 : DomainName) (bs : List UInt8) :
    encodeName n1 = some bs → encodeName n2 = some bs → n1 = n2 := by
  intro h1 h2
  have d1 := roundtrip n1 bs h1 [] []
  have d2 := roundtrip n2 bs h2 [] []
  rw [d1] at d2
  simp only [Option.some.injEq, Prod.mk.injEq] at d2
  exact d2.1

/-- Reserved label header bytes (`0x40..0xBF`) are rejected at `off`. -/
theorem decode_none_of_reserved (buf : ByteArray) (off : Nat) (b : UInt8) :
    byteAt buf off = some b → 64 ≤ b.toNat → b.toNat < 192 → decodeName buf off = none := by
  intro hb h64 h192
  cases h : decodeName buf off with
  | none => rfl
  | some p =>
    rcases p with ⟨n, e⟩
    have hdec := (decodeName_iff_Decodes buf off n e).mp h
    cases hdec <;> (exfalso; rw [hb] at *; simp_all; try omega)

end DnsCompress
