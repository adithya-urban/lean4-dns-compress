/-
Supporting proofs for `Message.lean`: pointer-cache equivalence and message framing.
Establishes `decodeNameCached_sound_complete`, `parseMessage_iff_ValidMessage`,
and rejection of short headers, truncated packets, and trailing bytes.
Does not verify RDATA contents, `Std.HashMap` runtime bounds, or `Main.lean` I/O.
-/

import DnsCompress.Name
import DnsCompress.Codec
import DnsCompress.Message
import DnsCompress.Proofs

namespace DnsCompress

private theorem decodesAt_end_le_limit (buf : ByteArray) (limit start p : Nat)
    (n : DomainName) (e : Nat) (hdec : DecodesAt buf limit start p n e) : e ≤ limit := by
  induction hdec with
  | root => omega
  | label => omega
  | ptr => omega

private theorem decodesAt_widen_limit (buf : ByteArray) (L1 L2 start p : Nat)
    (n : DomainName) (e : Nat)
    (hdec : DecodesAt buf L1 start p n e)
    (hstart : start ≤ L1) (hle : L1 ≤ L2) :
    DecodesAt buf L2 start p n e := by
  induction hdec with
  | root L1' start' p' hlim hb =>
    exact DecodesAt.root L2 start' p' (by omega) hb
  | label L1' start' p' b l rest endOff hlim hb hb0 hb64 hplim hread hrest hwire ih =>
    exact DecodesAt.label L2 start' p' b l rest endOff (by omega) hb hb0 hb64 (by omega)
      hread (ih hstart hle) hwire
  | ptr L1' start' p' b1 b2 t n e' hplim hb1 hb2 hb192 ht ht_lt hsub _ =>
    have hmin : Nat.min L2 start' = Nat.min L1' start' := by
      simp only [Nat.min_def]
      split <;> split <;> omega
    refine DecodesAt.ptr L2 start' p' b1 b2 t n e' (by omega) hb1 hb2 hb192 ht ht_lt ?_
    rw [hmin]
    exact hsub

-- Induction on the first `DecodesAt` derivation generalizing `L2`, `n2`, and `e2`.
-- Matches constructor tags by contradicting the header byte at `p`, and recurses on `L2.min _` in `ptr`.
private theorem decodesAt_deterministic_across_limits (buf : ByteArray) (L1 L2 start p : Nat)
    (n1 n2 : DomainName) (e1 e2 : Nat)
    (h1 : DecodesAt buf L1 start p n1 e1)
    (h2 : DecodesAt buf L2 start p n2 e2) : n1 = n2 ∧ e1 = e2 := by
  induction h1 generalizing L2 n2 e2 with
  | root _ _ p _ hb1 =>
    cases h2 with
    | root => exact ⟨rfl, rfl⟩
    | label _ _ _ b _ _ _ _ hb2 hb0 =>
      have heq := Option.some.inj (hb1.symm.trans hb2)
      subst heq; simp at hb0
    | ptr _ _ _ b1 _ _ _ _ _ hb2 _ hb192 =>
      have heq := Option.some.inj (hb1.symm.trans hb2)
      subst heq; simp at hb192
  | label _ _ p b l rest endOff _ hb1 hb0 hb64 _ hread1 hrest1 _ ih =>
    cases h2 with
    | root _ _ _ _ hb2 =>
      have heq := Option.some.inj (hb1.symm.trans hb2)
      subst heq; simp at hb0
    | label _ _ _ b' l' rest' endOff' _ hb2 _ _ _ hread2 hrest2 _ =>
      have hb_eq := Option.some.inj (hb1.symm.trans hb2)
      subst hb_eq
      have hl_eq := Option.some.inj (hread1.symm.trans hread2)
      subst hl_eq
      have hih := ih L2 rest' e2 hrest2
      exact ⟨congrArg (l :: ·) hih.1, hih.2⟩
    | ptr _ _ _ b1 _ _ _ _ _ hb2 _ hb192 =>
      have heq := Option.some.inj (hb1.symm.trans hb2)
      subst heq; omega
  | ptr _ _ p b1 b2 t n e' _ hb1 hb2 _ ht _ hsub ih =>
    cases h2 with
    | root _ _ _ _ hb' =>
      have heq := Option.some.inj (hb1.symm.trans hb')
      subst heq; simp_all
    | label _ _ _ b' _ _ _ _ hb' hb0 =>
      have heq := Option.some.inj (hb1.symm.trans hb')
      subst heq; omega
    | ptr _ _ _ b1' b2' t' n' e'' _ hb1' hb2' _ ht' _ hsub' =>
      have hb1_eq := Option.some.inj (hb1.symm.trans hb1')
      subst hb1_eq
      have hb2_eq := Option.some.inj (hb2.symm.trans hb2')
      subst hb2_eq
      have ht_eq : t' = t := by rw [ht, ht']
      subst ht_eq
      have hih := ih (Nat.min L2 _) _ _ hsub'
      exact ⟨hih.1, rfl⟩

private theorem go_none_of_p_ge_limit (buf : ByteArray) (limit start p total : Nat)
    (acc : List Label) (eo : Option Nat) (h : ¬ p < limit) :
    go buf limit start p total acc eo = none := by
  unfold go; simp [h]

private theorem go_none_of_byteAt_none (buf : ByteArray) (limit start p total : Nat)
    (acc : List Label) (eo : Option Nat) (hlim : p < limit) (hb : byteAt buf p = none) :
    go buf limit start p total acc eo = none := by
  unfold go; simp only [hlim, ↓reduceIte]
  split
  · rfl
  · rename_i b' hb'; rw [hb] at hb'; cases hb'

-- One-step unfolding of `go` when `p < limit` and `byteAt buf p = some b`.
private theorem go_unfold_byteAt_some (buf : ByteArray) (limit start p total : Nat)
    (acc : List Label) (eo : Option Nat) (hlim : p < limit) (b : UInt8) (hb : byteAt buf p = some b) :
    go buf limit start p total acc eo =
      let v := b.toNat
      if v = 0 then some (acc.reverse, eo.getD (p + 1))
      else if v < 64 then
        if total + 1 + v + 1 > 255 then none
        else if p + 1 + v > limit then none
        else match readBytes buf (p + 1) v with
          | none => none
          | some l => go buf limit start (p + 1 + v) (total + 1 + v) (l :: acc) eo
      else if v ≥ 192 then
        if p + 1 < limit then
          match byteAt buf (p + 1) with
          | none => none
          | some b2 =>
            let t := (v - 192) * 256 + b2.toNat
            if t < start then
              go buf (Nat.min limit start) t t total acc (some (eo.getD (p + 2)))
            else none
        else none
      else none := by
  conv => lhs; unfold go
  simp only [hlim, ↓reduceIte]
  split
  · rename_i hnone; rw [hb] at hnone; cases hnone
  · rename_i b' hb'; rw [hb] at hb'; cases hb'; rfl

private theorem goCached_none_of_p_ge_limit (buf : ByteArray) (limit start p total : Nat)
    (fullAcc : List Label) (endOff : Option Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) (cache : PtrCache)
    (h : ¬ p < limit) :
    goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache = none := by
  rw [goCached.eq_def]; simp [h]

private theorem goCached_none_of_byteAt_none (buf : ByteArray) (limit start p total : Nat)
    (fullAcc : List Label) (endOff : Option Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) (cache : PtrCache)
    (h : p < limit) (hb : byteAt buf p = none) :
    goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache = none := by
  rw [goCached.eq_def]
  simp only [h, ↓reduceIte]
  split
  · rfl
  · rename_i b' hb'; rw [hb] at hb'; cases hb'

-- One-step unfolding of `goCached` when `p < limit` and `byteAt buf p = some b`.
private theorem goCached_unfold_byteAt_some (buf : ByteArray) (limit start p total : Nat)
    (fullAcc : List Label) (endOff : Option Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) (cache : PtrCache)
    (h : p < limit) (b : UInt8) (hb : byteAt buf p = some b) :
    goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache =
      let v := b.toNat
      if v = 0 then
        let segs' := match curTarget? with
          | some t => (t, curAcc, curLen, p + 1) :: segs
          | none => segs
        let cache' := unwindPtrCache segs' [] 0 cache
        some (fullAcc.reverse, endOff.getD (p + 1), cache')
      else if v < 64 then
        if total + 1 + v + 1 > 255 then none
        else if p + 1 + v > limit then none
        else match readBytes buf (p + 1) v with
          | none => none
          | some l =>
            let stepLen := 1 + v
            goCached buf limit start (p + stepLen) (total + stepLen)
              (l :: fullAcc) endOff curTarget? (l :: curAcc) (curLen + stepLen) segs cache
      else if v ≥ 192 then
        if p + 1 < limit then
          match byteAt buf (p + 1) with
          | none => none
          | some b2 =>
            let t := (v - 192) * 256 + b2.toNat
            if t < start then
              let limit' := Nat.min limit start
              let endOffVal := endOff.getD (p + 2)
              let segs' := match curTarget? with
                | some tCur => (tCur, curAcc, curLen, p + 2) :: segs
                | none => segs
              match cache[t]? with
              | some (s, sLen, eTop) =>
                if eTop ≤ limit' && total + sLen + 1 ≤ 255 then
                  let cache' := unwindPtrCache segs' s sLen cache
                  some (fullAcc.reverse ++ s, endOffVal, cache')
                else none
              | none =>
                goCached buf limit' t t total fullAcc (some endOffVal) (some t) [] 0 segs' cache
            else none
        else none
      else none := by
  rw [goCached.eq_def]
  simp only [h, ↓reduceIte]
  split
  · rename_i hnone; rw [hb] at hnone; cases hnone
  · rename_i b' hb'; rw [hb] at hb'; cases hb'; rfl

/-- Invariant that every cached `(s, sLen, eTop)` entry decodes cleanly within `eTop ≤ buf.size`. -/
def CacheValid (buf : ByteArray) (cache : PtrCache) : Prop :=
  ∀ (t : Nat) (s : DomainName) (sLen eTop : Nat),
    cache[t]? = some (s, sLen, eTop) →
    DecodesAt buf eTop t t s eTop ∧ sLen = sumLens s ∧ t < eTop ∧ eTop ≤ buf.size

private def segsLen (segs : List (Nat × List Label × Nat × Nat)) : Nat :=
  (segs.map (fun s => s.2.2.1)).sum

private def CurRunOk (buf : ByteArray) (limit start p total : Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) : Prop :=
  match curTarget? with
  | none => segs = []
  | some tCur =>
    start = tCur ∧ tCur ≤ p ∧ tCur ≤ limit ∧
    curLen = sumLens curAcc ∧ segsLen segs + curLen ≤ total ∧
    (∀ (tail : DomainName) (e0 : Nat),
      DecodesAt buf limit tCur p tail e0 →
      e0 ≤ limit →
      wireLen (curAcc.reverse ++ tail) ≤ 255 →
      DecodesAt buf e0 tCur tCur (curAcc.reverse ++ tail) e0)

private def SegsOk (buf : ByteArray) (childTarget? : Option Nat) (childLimit : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) : Prop :=
  match segs with
  | [] => True
  | (t, revLabs, segLen, segEnd) :: rest =>
    (∃ tChild, childTarget? = some tChild ∧ tChild < t) ∧
    childLimit ≤ t ∧
    t < segEnd ∧ segEnd ≤ buf.size ∧
    segLen = sumLens revLabs ∧
    (∀ (tChild eChild : Nat) (suf : DomainName),
      childTarget? = some tChild →
      tChild < t → eChild ≤ t →
      wireLen (revLabs.reverse ++ suf) ≤ 255 →
      DecodesAt buf t tChild tChild suf eChild →
      DecodesAt buf segEnd t t (revLabs.reverse ++ suf) segEnd) ∧
    SegsOk buf (some t) segEnd rest

private theorem segsOk_weaken_limit (buf : ByteArray) (childTarget? : Option Nat)
    (L1 L2 : Nat) (segs : List (Nat × List Label × Nat × Nat))
    (hle : L1 ≤ L2) (h : SegsOk buf childTarget? L2 segs) :
    SegsOk buf childTarget? L1 segs := by
  cases segs with
  | nil => trivial
  | cons seg rest =>
    rcases seg with ⟨t, revLabs, segLen, segEnd⟩
    rcases h with ⟨ht, hlim, h1, h2, h3, h4, h5⟩
    exact ⟨ht, Nat.le_trans hle hlim, h1, h2, h3, h4, h5⟩

private theorem cacheValid_insert (buf : ByteArray) (cache : PtrCache)
    (t : Nat) (s : DomainName) (sLen eTop : Nat)
    (hcache : CacheValid buf cache)
    (hdec : DecodesAt buf eTop t t s eTop)
    (hlen : sLen = sumLens s)
    (hlt : t < eTop)
    (hle : eTop ≤ buf.size) :
    CacheValid buf (cache.insert t (s, sLen, eTop)) := by
  intro k s' sLen' eTop' hk
  rw [Std.HashMap.getElem?_insert] at hk
  by_cases htk : (t == k) = true
  · have hteq : t = k := beq_iff_eq.mp htk
    subst hteq
    simp only [htk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl, rfl⟩
    exact ⟨hdec, hlen, hlt, hle⟩
  · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hk
    exact hcache k s' sLen' eTop' hk

-- Induction on `segs` generalizing `tChild`, `eChild`, `suf`, `sufLen`, and `cache`.
-- Widens the child suffix to the parent target `t`, prepends `revLabs.reverse`, inserts into `cache`,
-- and preserves `CacheValid` across the remaining outer segments.
private theorem unwindPtrCache_valid (buf : ByteArray)
    (segs : List (Nat × List Label × Nat × Nat))
    (tChild eChild : Nat) (suf : DomainName) (sufLen : Nat) (cache : PtrCache)
    (hcache : CacheValid buf cache)
    (hsegs : SegsOk buf (some tChild) eChild segs)
    (hdec : DecodesAt buf eChild tChild tChild suf eChild)
    (hlen : sufLen = sumLens suf)
    (hlt : tChild < eChild)
    (hle : eChild ≤ buf.size)
    (hbound : segsLen segs + sufLen + 1 ≤ 255) :
    CacheValid buf (unwindPtrCache segs suf sufLen cache) := by
  induction segs generalizing tChild eChild suf sufLen cache with
  | nil => exact hcache
  | cons seg rest ih =>
    rcases seg with ⟨t, revLabs, segLen, segEnd⟩
    rcases hsegs with ⟨⟨t', ht', ht_lt⟩, he_le, ht_lt_end, hend_le, hsegLen, hstep, hrest⟩
    cases ht'
    have hwire' : wireLen (revLabs.reverse ++ suf) ≤ 255 := by
      unfold wireLen
      rw [sumLens_append, sumLens_reverse]
      simp only [segsLen, List.map_cons, List.sum_cons] at hbound
      omega
    have hdec_wide : DecodesAt buf t tChild tChild suf eChild :=
      decodesAt_widen_limit buf eChild t tChild tChild suf eChild hdec (by omega) he_le
    have hdec' : DecodesAt buf segEnd t t (revLabs.reverse ++ suf) segEnd :=
      hstep tChild eChild suf rfl ht_lt he_le hwire' hdec_wide
    have hlen' : segLen + sufLen = sumLens (revLabs.reverse ++ suf) := by
      rw [sumLens_append, sumLens_reverse, hsegLen, hlen]
    have hcache' := cacheValid_insert buf cache t (revLabs.reverse ++ suf) (segLen + sufLen) segEnd
      hcache hdec' hlen' ht_lt_end hend_le
    have hbound' : segsLen rest + (segLen + sufLen) + 1 ≤ 255 := by
      unfold segsLen at hbound ⊢
      simp only [List.map_cons, List.sum_cons] at hbound
      omega
    exact ih t segEnd (revLabs.reverse ++ suf) (segLen + sufLen) _ hcache' hrest hdec' hlen'
      ht_lt_end hend_le hbound'

-- Mutual equivalence between `goCached` and `go` by functional induction (`goCached.induct`),
-- generalizing the state (`limit`, `start`, `p`, `total`, `fullAcc`, `endOff`, `curTarget?`, `curAcc`,
-- `curLen`, `segs`) and maintaining `CurRunOk` and `SegsOk` so cache insertions stay `CacheValid`.
private theorem goCached_equiv (buf : ByteArray) (cache : PtrCache) (hcache : CacheValid buf cache)
    (limit start p total : Nat) (fullAcc : List Label) (endOff : Option Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) :
    CurRunOk buf limit start p total curTarget? curAcc curLen segs →
    SegsOk buf curTarget? limit segs →
    total = sumLens fullAcc →
    (∀ l ∈ fullAcc, LabelOk l) →
    total + 1 ≤ 255 →
    limit ≤ buf.size →
    start ≤ limit →
    start ≤ p →
    (∀ n e cache',
      goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache =
        some (n, e, cache') →
      go buf limit start p total fullAcc endOff = some (n, e) ∧ CacheValid buf cache') ∧
    (∀ n e,
      go buf limit start p total fullAcc endOff = some (n, e) →
      ∃ cache',
        goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache =
          some (n, e, cache') ∧ CacheValid buf cache') := by
  induction limit, start, p, total, fullAcc, endOff, curTarget?, curAcc, curLen, segs
    using goCached.induct (buf := buf) (cache := cache) with
  | case1 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim hbyte =>
    intro _ _ _ _ _ _ _ _
    constructor
    · intro n e cache' h; rw [goCached_none_of_byteAt_none buf _ _ _ _ _ _ _ _ _ _ _ hlim hbyte] at h; cases h
    · intro n e h; rw [go_none_of_byteAt_none buf _ _ _ _ _ _ hlim hbyte] at h; cases h
  -- Root byte: close the active segment (if any) and unwind `segs` into `cache`.
  | case2 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 =>
    intro hcur hsegs htot _ hbound hlim_sz hstart_lim hstart_p
    dsimp only [v] at hv0
    have hgo_eq : go buf limit start p total fullAcc endOff =
        some (fullAcc.reverse, endOff.getD (p + 1)) := by
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, ↓reduceIte]
    cases hct : curTarget? with
    | none =>
      rw [hct] at hcur
      have hnil : segs = [] := hcur
      subst hnil
      have hgc_eq : goCached buf limit start p total fullAcc endOff none curAcc curLen [] cache =
          some (fullAcc.reverse, endOff.getD (p + 1), cache) := by
        rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
        simp only [hv0, ↓reduceIte, unwindPtrCache]
      constructor
      · intro n e cache' h
        rw [hgc_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hgo_eq, hcache⟩
      · intro n e h
        rw [hgo_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hgc_eq, hcache⟩
    | some tCur =>
      rw [hct] at hcur hsegs
      have hcv : CacheValid buf
          (unwindPtrCache ((tCur, curAcc, curLen, p + 1) :: segs) [] 0 cache) := by
        rcases hcur with ⟨rfl, htp, htlim, hcurLen, hle_tot, hrun⟩
        have hb0 : b = 0 := UInt8.toNat_inj.mp hv0
        subst hb0
        have hdec_root : DecodesAt buf limit start p [] (p + 1) :=
          DecodesAt.root limit start p hlim hbyte
        have hwire_cur : wireLen (curAcc.reverse ++ []) ≤ 255 := by
          unfold wireLen
          rw [List.append_nil, sumLens_reverse, ← hcurLen]
          omega
        have hdec_cur : DecodesAt buf (p + 1) start start curAcc.reverse (p + 1) := by
          simpa using hrun [] (p + 1) hdec_root (by omega) hwire_cur
        have hcurLen' : curLen = sumLens curAcc.reverse := by
          rw [sumLens_reverse]; exact hcurLen
        have hcache1 := cacheValid_insert buf cache start curAcc.reverse curLen (p + 1)
          hcache hdec_cur hcurLen' (by omega) (by omega)
        have hsegs_w := segsOk_weaken_limit buf (some start) (p + 1) limit segs (by omega) hsegs
        have hbound_w : segsLen segs + curLen + 1 ≤ 255 := by omega
        simpa [unwindPtrCache] using unwindPtrCache_valid buf segs start (p + 1)
          curAcc.reverse curLen _ hcache1 hsegs_w hdec_cur hcurLen' (by omega) (by omega) hbound_w
      have hgc_eq : goCached buf limit start p total fullAcc endOff (some tCur) curAcc curLen segs cache =
          some (fullAcc.reverse, endOff.getD (p + 1),
            unwindPtrCache ((tCur, curAcc, curLen, p + 1) :: segs) [] 0 cache) := by
        rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
        simp only [hv0, ↓reduceIte]
      constructor
      · intro n e cache' h
        rw [hgc_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hgo_eq, hcv⟩
      · intro n e h
        rw [hgo_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hgc_eq, hcv⟩
  | case3 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hgt =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hgt
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, ↓reduceIte] at h
      cases h
  | case4 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hgt hplim =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hgt hplim
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, hplim, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, hplim, ↓reduceIte] at h
      cases h
  | case5 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hgt hplim hread =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hgt hplim hread
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, hplim, hread, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hgt, hplim, hread, ↓reduceIte] at h
      cases h
  -- Valid label step: extend `fullAcc` and `curAcc` and apply the induction hypothesis.
  | case6 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hgt hplim l hread stepLen ih =>
    intro hcur hsegs htot hfull hbound hlim_sz hstart_lim hstart_p
    dsimp only [v] at hv0 hv64 hgt hplim hread stepLen
    have hlen_l : l.length = b.toNat := readBytes_length buf (p + 1) b.toNat l hread
    have hlab : LabelOk l := ⟨by omega, by omega⟩
    have hfull' : ∀ x ∈ l :: fullAcc, LabelOk x := by
      intro x hx
      cases hx with
      | head => exact hlab
      | tail _ hm => exact hfull x hm
    have htot' : total + (1 + b.toNat) = sumLens (l :: fullAcc) := by
      simp only [sumLens, List.map_cons, List.sum_cons, hlen_l, htot]
      omega
    have hcur' : CurRunOk buf limit start (p + (1 + b.toNat)) (total + (1 + b.toNat))
        curTarget? (l :: curAcc) (curLen + (1 + b.toNat)) segs := by
      cases curTarget? with
      | none => exact hcur
      | some tCur =>
        rcases hcur with ⟨rfl, htp, htlim, hcurLen, hle_tot, hrun⟩
        refine ⟨rfl, by omega, htlim, ?_, ?_, ?_⟩
        · simp only [sumLens, List.map_cons, List.sum_cons, hlen_l, hcurLen]
          omega
        · omega
        · intro tail e0 hdec_tail he0 hwire_cons
          have hwire_tail : wireLen (l :: tail) ≤ 255 := by
            have h1 := hwire_cons
            unfold wireLen at h1 ⊢
            rw [List.reverse_cons, List.append_assoc, sumLens_append] at h1
            simp only [List.singleton_append] at h1
            omega
          have hdec_step : DecodesAt buf limit start p (l :: tail) e0 :=
            DecodesAt.label limit start p b l tail e0 hlim hbyte (by omega) hv64 (by omega) hread
              (by simpa [Nat.add_assoc] using hdec_tail) hwire_tail
          simpa [List.append_assoc] using hrun (l :: tail) e0 hdec_step he0
            (by simpa [List.append_assoc] using hwire_cons)
    have hih := ih hcur' hsegs htot' hfull' (by omega) hlim_sz hstart_lim (by omega)
    have hgc_step : goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache =
        goCached buf limit start (p + stepLen) (total + stepLen) (l :: fullAcc) endOff
          curTarget? (l :: curAcc) (curLen + stepLen) segs cache := by
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hgt, hplim, hread, ↓reduceIte]
      simp only [stepLen, v]
    have hgo_step : go buf limit start p total fullAcc endOff =
        go buf limit start (p + stepLen) (total + stepLen) (l :: fullAcc) endOff := by
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hgt, hplim, hread, ↓reduceIte]
      simp only [stepLen, v, Nat.add_assoc]
    constructor
    · intro n e cache' h
      rw [hgc_step] at h
      rcases hih.1 n e cache' h with ⟨hgo', hcv⟩
      rw [hgo_step]
      exact ⟨hgo', hcv⟩
    · intro n e h
      rw [hgo_step] at h
      rcases hih.2 n e h with ⟨cache', hgc', hcv⟩
      exact ⟨cache', hgc_step.symm ▸ hgc', hcv⟩
  | case7 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim hb2 =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hv192
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, hb2, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, hb2, ↓reduceIte] at h
      cases h
  -- Cache hit passing `eTop ≤ limit'` and length budget: shift cached suffix via `go_shift` and unwind `segs`.
  | case8 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim b2 hb2
      t ht limit' s sLen eTop hcache_t hcond =>
    intro hcur hsegs htot _ hbound hlim_sz hstart_lim hstart_p
    dsimp only [t, v] at hv0 hv64 hv192 ht hcache_t
    dsimp only [limit'] at hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨heTop_le, hlen_le⟩
    rcases hcache _ s sLen eTop hcache_t with ⟨hdec_s, hsLen_eq, ht_lt_eTop, heTop_le_buf⟩
    have hmin_eq : Nat.min limit start ≤ start := Nat.min_le_right limit start
    have hdec_tight : DecodesAt buf (Nat.min limit start) t t s eTop :=
      decodesAt_widen_limit buf eTop (Nat.min limit start) t t s eTop hdec_s (Nat.le_of_lt ht_lt_eTop) heTop_le
    have hwire_s : wireLen s ≤ 255 := by
      unfold wireLen; rw [← hsLen_eq]; omega
    have hgo_sub : go buf (Nat.min limit start) t t 0 [] none = some (s, eTop) :=
      decodesAt_to_go buf (Nat.min limit start) t t s eTop hdec_tight 0 [] none rfl (by simpa using hwire_s)
    have hgo_shift : go buf (Nat.min limit start) t t total fullAcc (some (endOff.getD (p + 2))) =
        some (fullAcc.reverse ++ s, endOff.getD (p + 2)) := by
      have := go_shift buf (Nat.min limit start) t t total fullAcc (some (endOff.getD (p + 2))) s eTop hgo_sub htot
        (by unfold wireLen at hwire_s; rw [← hsLen_eq]; omega)
      simpa using this
    have hgo_eq : go buf limit start p total fullAcc endOff =
        some (fullAcc.reverse ++ s, endOff.getD (p + 2)) := by
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
      exact hgo_shift
    cases hct : curTarget? with
    | none =>
      rw [hct] at hcur
      have hnil : segs = [] := hcur
      subst hnil
      have hgc_eq : goCached buf limit start p total fullAcc endOff none curAcc curLen [] cache =
          some (fullAcc.reverse ++ s, endOff.getD (p + 2), cache) := by
        rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
        simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
        rw [hcache_t]
        simp only [heTop_le, hlen_le, decide_true, Bool.and_self, ↓reduceIte, unwindPtrCache]
      constructor
      · intro n e cache' h
        rw [hgc_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hgo_eq, hcache⟩
      · intro n e h
        rw [hgo_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hgc_eq, hcache⟩
    | some tCur =>
      rw [hct] at hcur hsegs
      have hcv : CacheValid buf (unwindPtrCache ((tCur, curAcc, curLen, p + 2) :: segs) s sLen cache) := by
        rcases hcur with ⟨rfl, htp, htlim, hcurLen, hle_tot, hrun⟩
        have hmin_tCur : Nat.min limit start = start := Nat.min_eq_right htlim
        have hdec_tCur_s : DecodesAt buf start t t s eTop := by
          rw [← hmin_tCur]; exact hdec_tight
        have hdec_ptr : DecodesAt buf limit start p s (p + 2) := by
          refine DecodesAt.ptr limit start p b b2 t s eTop hplim hbyte hb2 hv192 rfl ht ?_
          rw [hmin_tCur]; exact hdec_tCur_s
        have hwire_cur : wireLen (curAcc.reverse ++ s) ≤ 255 := by
          unfold wireLen; rw [sumLens_append, sumLens_reverse, ← hcurLen, ← hsLen_eq]; omega
        have hdec_cur : DecodesAt buf (p + 2) start start (curAcc.reverse ++ s) (p + 2) :=
          hrun s (p + 2) hdec_ptr (by omega) hwire_cur
        have hlen_cur : curLen + sLen = sumLens (curAcc.reverse ++ s) := by
          rw [sumLens_append, sumLens_reverse, hcurLen, hsLen_eq]
        have hcache1 := cacheValid_insert buf cache start (curAcc.reverse ++ s) (curLen + sLen) (p + 2)
          hcache hdec_cur hlen_cur (by omega) (by omega)
        have hsegs_w := segsOk_weaken_limit buf (some start) (p + 2) limit segs (by omega) hsegs
        have hbound_w : segsLen segs + (curLen + sLen) + 1 ≤ 255 := by omega
        simpa [unwindPtrCache] using unwindPtrCache_valid buf segs start (p + 2)
          (curAcc.reverse ++ s) (curLen + sLen) _ hcache1 hsegs_w hdec_cur hlen_cur
          (by omega) (by omega) hbound_w
      have hgc_eq : goCached buf limit start p total fullAcc endOff (some tCur) curAcc curLen segs cache =
          some (fullAcc.reverse ++ s, endOff.getD (p + 2),
            unwindPtrCache ((tCur, curAcc, curLen, p + 2) :: segs) s sLen cache) := by
        rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
        simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
        rw [hcache_t]
        simp only [heTop_le, hlen_le, decide_true, Bool.and_self, ↓reduceIte]
      constructor
      · intro n e cache' h
        rw [hgc_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hgo_eq, hcv⟩
      · intro n e h
        rw [hgo_eq] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, hgc_eq, hcv⟩
  -- Cache hit failing `eTop ≤ limit'` or length budget: show `go` must also return `none` by determinism.
  | case9 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim b2 hb2
      t ht limit' s sLen eTop hcache_t hcond =>
    intro _ _ htot hfull hbound _ _ _
    dsimp only [t, v] at hv0 hv64 hv192 ht hcache_t
    dsimp only [limit'] at hcond
    rcases hcache _ s sLen eTop hcache_t with ⟨hdec_s, hsLen_eq, _, _⟩
    have hgc_eq : goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache = none := by
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
      rw [hcache_t]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro n e cache' h; rw [hgc_eq] at h; cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte] at h
      have hdec_go := go_to_DecodesAt buf (Nat.min limit start) t t total fullAcc (some (endOff.getD (p + 2))) n e
        htot hfull hbound h
      rcases hdec_go with ⟨tail, e0, hn_eq, _, hdec_tail⟩
      have hdet := decodesAt_deterministic_across_limits buf eTop (Nat.min limit start) t t s tail eTop e0 hdec_s hdec_tail
      rcases hdet with ⟨rfl, rfl⟩
      have heTop_le : eTop ≤ Nat.min limit start := decodesAt_end_le_limit buf (Nat.min limit start) t t s eTop hdec_tail
      have hvalid := go_valid buf (Nat.min limit start) t t total fullAcc (some (endOff.getD (p + 2))) n e htot hfull hbound h
      have hwire_n := hvalid.2
      rw [hn_eq] at hwire_n
      unfold wireLen at hwire_n
      rw [sumLens_append, sumLens_reverse, ← htot, ← hsLen_eq] at hwire_n
      have : (decide (eTop ≤ Nat.min limit start) && decide (total + sLen + 1 ≤ 255)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      contradiction
  -- Cache miss: push active run onto `segs`, open a new segment at `(t, [] , 0)`, and recurse.
  | case10 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim b2 hb2
      t ht limit' endOffVal segs' hcache_t ih =>
    intro hcur hsegs htot hfull hbound hlim_sz hstart_lim hstart_p
    dsimp only [t, v] at hv0 hv64 hv192 ht hcache_t ih ⊢
    have hlim'_le : limit' ≤ buf.size := Nat.le_trans (Nat.min_le_left _ _) hlim_sz
    have ht_le_lim' : t ≤ limit' := by
      simp only [limit', Nat.le_min]
      exact ⟨Nat.le_trans (Nat.le_of_lt ht) hstart_lim, Nat.le_of_lt ht⟩
    have hcur' : CurRunOk buf limit' t t total (some t) [] 0 segs' := by
      refine ⟨rfl, Nat.le_refl _, ht_le_lim', rfl, ?_, ?_⟩
      · cases curTarget? with
        | none =>
          have hnil : segs = [] := hcur
          subst hnil
          simp [segs', segsLen]
        | some tCur =>
          rcases hcur with ⟨_, _, _, _, hle_tot, _⟩
          simp only [segs', segsLen, List.map_cons, List.sum_cons] at hle_tot ⊢
          omega
      · intro tail e0 hdec_tail he0 _
        exact decodesAt_tighten_limit buf limit' e0 t t tail e0 hdec_tail
          (by have := decodesAt_p_lt_end buf limit' t t tail e0 hdec_tail; omega) he0 (Nat.le_refl _)
    have hsegs' : SegsOk buf (some t) limit' segs' := by
      cases curTarget? with
      | none =>
        have hnil : segs = [] := hcur
        subst hnil
        simp [segs', SegsOk]
      | some tCur =>
        rcases hcur with ⟨rfl, htp, htlim, hcurLen, hle_tot, hrun⟩
        have hlim_le_tCur : limit' ≤ start := Nat.min_le_right limit start
        have hmin_tCur : Nat.min limit start = start := Nat.min_eq_right htlim
        refine ⟨⟨t, rfl, ht⟩, hlim_le_tCur, by omega, by omega, hcurLen, ?_, ?_⟩
        · intro tChild eChild suf htChild _ heChild hwire_suf hdec_suf
          have htc : t = tChild := Option.some.inj htChild
          subst htc
          have hdec_ptr : DecodesAt buf limit start p suf (p + 2) := by
            refine DecodesAt.ptr limit start p b b2 t suf eChild hplim hbyte hb2 hv192 rfl ht ?_
            rw [hmin_tCur]; exact hdec_suf
          exact hrun suf (p + 2) hdec_ptr (by omega) hwire_suf
        · exact segsOk_weaken_limit buf (some start) (p + 2) limit segs (by omega) hsegs
    have hih := ih hcur' hsegs' htot hfull hbound hlim'_le ht_le_lim' (Nat.le_refl _)
    have hgc_step : goCached buf limit start p total fullAcc endOff curTarget? curAcc curLen segs cache =
        goCached buf limit' t t total fullAcc (some endOffVal) (some t) [] 0 segs' cache := by
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
      rw [hcache_t]
      rfl
    have hgo_step : go buf limit start p total fullAcc endOff =
        go buf limit' t t total fullAcc (some endOffVal) := by
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte]
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte]
      rfl
    constructor
    · intro n e cache' h
      rw [hgc_step] at h
      rcases hih.1 n e cache' h with ⟨hgo', hcv⟩
      rw [hgo_step]
      exact ⟨hgo', hcv⟩
    · intro n e h
      rw [hgo_step] at h
      rcases hih.2 n e h with ⟨cache', hgc', hcv⟩
      exact ⟨cache', hgc_step.symm ▸ hgc', hcv⟩
  | case11 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim b2 hb2 t ht =>
    intro _ _ _ _ _ _ _ _
    dsimp only [t, v] at hv0 hv64 hv192 ht
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, hb2, ht, ↓reduceIte] at h
      cases h
  | case12 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 hplim =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hv192
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, hplim, ↓reduceIte] at h
      cases h
  | case13 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim b hbyte v hv0 hv64 hv192 =>
    intro _ _ _ _ _ _ _ _
    dsimp only [v] at hv0 hv64 hv192
    constructor
    · intro n e cache' h
      rw [goCached_unfold_byteAt_some buf _ _ _ _ _ _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, ↓reduceIte] at h
      cases h
    · intro n e h
      rw [go_unfold_byteAt_some buf _ _ _ _ _ _ hlim b hbyte] at h
      simp only [hv0, hv64, hv192, ↓reduceIte] at h
      cases h
  | case14 limit start p total fullAcc endOff curTarget? curAcc curLen segs hlim =>
    intro _ _ _ _ _ _ _ _
    constructor
    · intro n e cache' h; rw [goCached_none_of_p_ge_limit buf _ _ _ _ _ _ _ _ _ _ _ hlim] at h; cases h
    · intro n e h; rw [go_none_of_p_ge_limit buf _ _ _ _ _ _ hlim] at h; cases h

/-- Cached decoding matches `decodeName` in both directions and preserves `CacheValid`. -/
theorem decodeNameCached_sound_complete (buf : ByteArray) (off : Nat) (cache : PtrCache)
    (hcache : CacheValid buf cache) :
    (∀ n e cache',
      decodeNameCached buf off cache = some (n, e, cache') →
      decodeName buf off = some (n, e) ∧ CacheValid buf cache') ∧
    (∀ n e,
      decodeName buf off = some (n, e) →
      ∃ cache', decodeNameCached buf off cache = some (n, e, cache') ∧ CacheValid buf cache') := by
  by_cases hoff : off < buf.size
  · exact goCached_equiv buf cache hcache buf.size off off 0 [] none none [] 0 []
      rfl trivial rfl (fun _ hx => nomatch hx) (by omega) (Nat.le_refl _) (Nat.le_of_lt hoff) (Nat.le_refl _)
  · constructor
    · intro n e cache' h
      unfold decodeNameCached goCached at h
      simp [hoff] at h
    · intro n e h
      rw [decode_oob buf off (Nat.le_of_not_lt hoff)] at h
      cases h

/-- Inductive specification of `k` valid DNS question entries starting at `off`. -/
inductive ValidQuestions (buf : ByteArray) :
    Nat → Nat → List (Section × DomainName × Nat × Nat) → Nat → Prop where
  | zero (off : Nat) :
      ValidQuestions buf off 0 [] off
  | succ (off k : Nat) (name : DomainName) (p qtype qclass endOff : Nat)
      (rest : List (Section × DomainName × Nat × Nat)) :
      Decodes buf off name p →
      u16At buf p = some qtype →
      u16At buf (p + 2) = some qclass →
      ValidQuestions buf (p + 4) k rest endOff →
      ValidQuestions buf off (k + 1) ((Section.qd, name, qtype, qclass) :: rest) endOff

/-- Inductive specification of `k` valid DNS resource records in section `sec` starting at `off`. -/
inductive ValidRRs (sec : Section) (buf : ByteArray) :
    Nat → Nat → List (Section × DomainName × Nat × Nat) → Nat → Prop where
  | zero (off : Nat) :
      ValidRRs sec buf off 0 [] off
  | succ (off k : Nat) (name : DomainName) (p rtype rclass rdlen endOff : Nat)
      (rest : List (Section × DomainName × Nat × Nat)) :
      Decodes buf off name p →
      u16At buf p = some rtype →
      u16At buf (p + 2) = some rclass →
      u16At buf (p + 8) = some rdlen →
      p + 10 + rdlen ≤ buf.size →
      ValidRRs sec buf (p + 10 + rdlen) k rest endOff →
      ValidRRs sec buf off (k + 1) ((sec, name, rtype, rclass) :: rest) endOff

/-- Relational specification of a DNS wire message ending exactly at `buf.size`. -/
def ValidMessage (buf : ByteArray) (entries : List (Section × DomainName × Nat × Nat)) : Prop :=
  12 ≤ buf.size ∧
  ∃ qdCount anCount nsCount arCount p1 p2 p3 qds ans nss ars,
    u16At buf 4 = some qdCount ∧
    u16At buf 6 = some anCount ∧
    u16At buf 8 = some nsCount ∧
    u16At buf 10 = some arCount ∧
    ValidQuestions buf 12 qdCount qds p1 ∧
    ValidRRs .an buf p1 anCount ans p2 ∧
    ValidRRs .ns buf p2 nsCount nss p3 ∧
    ValidRRs .ar buf p3 arCount ars buf.size ∧
    entries = qds ++ (ans ++ (nss ++ ars))

-- Induction on `k` generalizing `off`, `cache`, and `acc`; threads `CacheValid` across
-- question entries and emits `ValidQuestions` for the suffix `tail` from `off` onward.
private theorem walkQuestionsAux_sound (buf : ByteArray) (k off : Nat) (cache : PtrCache)
    (acc : List (Section × DomainName × Nat × Nat))
    (entries : List (Section × DomainName × Nat × Nat)) (endOff : Nat) (cache' : PtrCache)
    (hcache : CacheValid buf cache)
    (hwalk : walkQuestionsAux buf off cache acc k = some (entries, endOff, cache')) :
    ∃ tail, entries = acc.reverse ++ tail ∧ ValidQuestions buf off k tail endOff ∧ CacheValid buf cache' := by
  induction k generalizing off cache acc with
  | zero =>
    simp only [walkQuestionsAux, Option.some.injEq, Prod.mk.injEq] at hwalk
    rcases hwalk with ⟨rfl, rfl, rfl⟩
    exact ⟨[], by simp, ValidQuestions.zero off, hcache⟩
  | succ k ih =>
    simp only [walkQuestionsAux, bind, Option.bind] at hwalk
    cases hdec : decodeNameCached buf off cache with
    | none => simp [hdec] at hwalk
    | some res =>
      rcases res with ⟨name, p, cache1⟩
      simp only [hdec] at hwalk
      have hsc := (decodeNameCached_sound_complete buf off cache hcache).1 name p cache1 hdec
      cases hqt : u16At buf p with
      | none => simp [hqt] at hwalk
      | some qtype =>
        simp only [hqt] at hwalk
        cases hqc : u16At buf (p + 2) with
        | none => simp [hqc] at hwalk
        | some qclass =>
          simp only [hqc] at hwalk
          have hih := ih (p + 4) cache1 ((Section.qd, name, qtype, qclass) :: acc) hsc.2 hwalk
          rcases hih with ⟨tail, hent, hvq, hcv⟩
          refine ⟨(Section.qd, name, qtype, qclass) :: tail, ?_, ?_, hcv⟩
          · simpa [List.append_assoc] using hent
          · exact ValidQuestions.succ off k name p qtype qclass endOff tail
              ((decodeName_iff_Decodes buf off name p).mp hsc.1) hqt hqc hvq

private theorem walkQuestionsAux_complete (buf : ByteArray) (k off : Nat)
    (tail : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hvq : ValidQuestions buf off k tail endOff) :
    ∀ (cache : PtrCache) (acc : List (Section × DomainName × Nat × Nat)),
      CacheValid buf cache →
      ∃ cache', walkQuestionsAux buf off cache acc k = some (acc.reverse ++ tail, endOff, cache') ∧
        CacheValid buf cache' := by
  induction hvq with
  | zero off =>
    intro cache acc hcache
    exact ⟨cache, by simp [walkQuestionsAux], hcache⟩
  | succ off k name p qtype qclass endOff rest hdec hqt hqc hrest ih =>
    intro cache acc hcache
    have hname : decodeName buf off = some (name, p) := (decodeName_iff_Decodes buf off name p).mpr hdec
    rcases (decodeNameCached_sound_complete buf off cache hcache).2 name p hname with ⟨cache1, hc1, hcv1⟩
    rcases ih cache1 ((Section.qd, name, qtype, qclass) :: acc) hcv1 with ⟨cache', hwalk, hcv'⟩
    refine ⟨cache', ?_, hcv'⟩
    simp only [walkQuestionsAux, bind, Option.bind, hc1, hqt, hqc]
    simpa [List.append_assoc] using hwalk

-- Induction on `k` generalizing `off`, `cache`, and `acc`; threads `CacheValid` across
-- resource records, checks `p + 10 + rdlen ≤ buf.size`, and builds `ValidRRs` for `tail`.
private theorem walkRRsAux_sound (sec : Section) (buf : ByteArray) (k off : Nat) (cache : PtrCache)
    (acc : List (Section × DomainName × Nat × Nat))
    (entries : List (Section × DomainName × Nat × Nat)) (endOff : Nat) (cache' : PtrCache)
    (hcache : CacheValid buf cache)
    (hwalk : walkRRsAux sec buf off cache acc k = some (entries, endOff, cache')) :
    ∃ tail, entries = acc.reverse ++ tail ∧ ValidRRs sec buf off k tail endOff ∧ CacheValid buf cache' := by
  induction k generalizing off cache acc with
  | zero =>
    simp only [walkRRsAux, Option.some.injEq, Prod.mk.injEq] at hwalk
    rcases hwalk with ⟨rfl, rfl, rfl⟩
    exact ⟨[], by simp, ValidRRs.zero off, hcache⟩
  | succ k ih =>
    simp only [walkRRsAux, bind, Option.bind] at hwalk
    cases hdec : decodeNameCached buf off cache with
    | none => simp [hdec] at hwalk
    | some res =>
      rcases res with ⟨name, p, cache1⟩
      simp only [hdec] at hwalk
      have hsc := (decodeNameCached_sound_complete buf off cache hcache).1 name p cache1 hdec
      cases hrt : u16At buf p with
      | none => simp [hrt] at hwalk
      | some rtype =>
        simp only [hrt] at hwalk
        cases hrc : u16At buf (p + 2) with
        | none => simp [hrc] at hwalk
        | some rclass =>
          simp only [hrc] at hwalk
          cases hrd : u16At buf (p + 8) with
          | none => simp [hrd] at hwalk
          | some rdlen =>
            simp only [hrd] at hwalk
            split at hwalk
            · contradiction
            · rename_i hle
              have hih := ih (p + 10 + rdlen) cache1 ((sec, name, rtype, rclass) :: acc) hsc.2 hwalk
              rcases hih with ⟨tail, hent, hvrr, hcv⟩
              refine ⟨(sec, name, rtype, rclass) :: tail, ?_, ?_, hcv⟩
              · simpa [List.append_assoc] using hent
              · exact ValidRRs.succ off k name p rtype rclass rdlen endOff tail
                  ((decodeName_iff_Decodes buf off name p).mp hsc.1) hrt hrc hrd (by omega) hvrr

private theorem walkRRsAux_complete (sec : Section) (buf : ByteArray) (k off : Nat)
    (tail : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hvrr : ValidRRs sec buf off k tail endOff) :
    ∀ (cache : PtrCache) (acc : List (Section × DomainName × Nat × Nat)),
      CacheValid buf cache →
      ∃ cache', walkRRsAux sec buf off cache acc k = some (acc.reverse ++ tail, endOff, cache') ∧
        CacheValid buf cache' := by
  induction hvrr with
  | zero off =>
    intro cache acc hcache
    exact ⟨cache, by simp [walkRRsAux], hcache⟩
  | succ off k name p rtype rclass rdlen endOff rest hdec hrt hrc hrd _ hrest ih =>
    intro cache acc hcache
    have hname : decodeName buf off = some (name, p) := (decodeName_iff_Decodes buf off name p).mpr hdec
    rcases (decodeNameCached_sound_complete buf off cache hcache).2 name p hname with ⟨cache1, hc1, hcv1⟩
    rcases ih cache1 ((sec, name, rtype, rclass) :: acc) hcv1 with ⟨cache', hwalk, hcv'⟩
    refine ⟨cache', ?_, hcv'⟩
    have hnot : ¬p + 10 + rdlen > buf.size := by omega
    simp only [walkRRsAux, bind, Option.bind, hc1, hrt, hrc, hrd, hnot, ↓reduceIte]
    simpa [List.append_assoc] using hwalk

private theorem cacheValid_empty (buf : ByteArray) :
    CacheValid buf (Std.HashMap.emptyWithCapacity 64) := by
  intro t s sLen eTop hk
  rw [Std.HashMap.getElem?_emptyWithCapacity] at hk
  cases hk

-- Forward direction unpacks `parseMessage` step-by-step via `walkQuestionsAux_sound` and
-- `walkRRsAux_sound`, ending with `endOff = buf.size`; backward direction feeds `ValidMessage`
-- witnesses into `walkQuestionsAux_complete` and `walkRRsAux_complete`.
/-- Exact equivalence between `parseMessage` and the relational spec `ValidMessage`. -/
theorem parseMessage_iff_ValidMessage (buf : ByteArray) (entries : List (Section × DomainName × Nat × Nat)) :
    parseMessage buf = some entries ↔ ValidMessage buf entries := by
  constructor
  · intro h
    unfold parseMessage at h
    split at h
    · contradiction
    · rename_i hsz
      simp only [bind, Option.bind] at h
      cases hqd : u16At buf 4 with
      | none => simp [hqd] at h
      | some qdCount =>
        simp only [hqd] at h
        cases han : u16At buf 6 with
        | none => simp [han] at h
        | some anCount =>
          simp only [han] at h
          cases hns : u16At buf 8 with
          | none => simp [hns] at h
          | some nsCount =>
            simp only [hns] at h
            cases har : u16At buf 10 with
            | none => simp [har] at h
            | some arCount =>
              simp only [har] at h
              cases hwq : walkQuestionsAux buf 12 (Std.HashMap.emptyWithCapacity 64) [] qdCount with
              | none => simp [hwq] at h
              | some res1 =>
                rcases res1 with ⟨qds, p1, cache1⟩
                simp only [hwq] at h
                have hq := walkQuestionsAux_sound buf qdCount 12 _ [] qds p1 cache1
                  (cacheValid_empty buf) hwq
                rcases hq with ⟨qds', hqeq, hvq, hcv1⟩
                simp only [List.reverse_nil, List.nil_append] at hqeq
                rcases hqeq with rfl
                cases hwa : walkRRsAux .an buf p1 cache1 [] anCount with
                | none => simp [hwa] at h
                | some res2 =>
                  rcases res2 with ⟨ans, p2, cache2⟩
                  simp only [hwa] at h
                  have ha := walkRRsAux_sound .an buf anCount p1 cache1 [] ans p2 cache2 hcv1 hwa
                  rcases ha with ⟨ans', haeq, hva, hcv2⟩
                  simp only [List.reverse_nil, List.nil_append] at haeq
                  rcases haeq with rfl
                  cases hwn : walkRRsAux .ns buf p2 cache2 [] nsCount with
                  | none => simp [hwn] at h
                  | some res3 =>
                    rcases res3 with ⟨nss, p3, cache3⟩
                    simp only [hwn] at h
                    have hn := walkRRsAux_sound .ns buf nsCount p2 cache2 [] nss p3 cache3 hcv2 hwn
                    rcases hn with ⟨nss', hneq, hvn, hcv3⟩
                    simp only [List.reverse_nil, List.nil_append] at hneq
                    rcases hneq with rfl
                    cases hwr : walkRRsAux .ar buf p3 cache3 [] arCount with
                    | none => simp [hwr] at h
                    | some res4 =>
                      rcases res4 with ⟨ars, endOff, cache4⟩
                      simp only [hwr] at h
                      have hr := walkRRsAux_sound .ar buf arCount p3 cache3 [] ars endOff cache4 hcv3 hwr
                      rcases hr with ⟨ars', hreq, hvr, _⟩
                      simp only [List.reverse_nil, List.nil_append] at hreq
                      rcases hreq with rfl
                      split at h
                      · contradiction
                      · rename_i hne
                        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
                        subst hne
                        simp only [pure, Option.some.injEq] at h
                        exact ⟨by omega, qdCount, anCount, nsCount, arCount, p1, p2, p3,
                          qds, ans, nss, ars, hqd, han, hns, har, hvq, hva, hvn, hvr, h.symm⟩
  · rintro ⟨hsz, qdCount, anCount, nsCount, arCount, p1, p2, p3, qds, ans, nss, ars,
      hqd, han, hns, har, hvq, hva, hvn, hvr, rfl⟩
    have hnot : ¬buf.size < 12 := by omega
    rcases walkQuestionsAux_complete buf qdCount 12 qds p1 hvq
      (Std.HashMap.emptyWithCapacity 64) [] (cacheValid_empty buf) with ⟨cache1, hwq, hcv1⟩
    rcases walkRRsAux_complete .an buf anCount p1 ans p2 hva cache1 [] hcv1 with ⟨cache2, hwa, hcv2⟩
    rcases walkRRsAux_complete .ns buf nsCount p2 nss p3 hvn cache2 [] hcv2 with ⟨cache3, hwn, hcv3⟩
    rcases walkRRsAux_complete .ar buf arCount p3 ars buf.size hvr cache3 [] hcv3 with ⟨cache4, hwr, _⟩
    simp only [List.reverse_nil, List.nil_append] at hwq hwa hwn hwr
    unfold parseMessage
    simp only [hnot, ↓reduceIte, bind, Option.bind, hqd, han, hns, har, hwq, hwa, hwn, hwr,
      bne_self_eq_false, Bool.false_eq_true, pure]

private theorem u16At_lt_65536 (buf : ByteArray) (off v : Nat) :
    u16At buf off = some v → v < 65536 := by
  intro h
  unfold u16At at h
  simp only [bind, Option.bind] at h
  cases h1 : byteAt buf off with
  | none => simp [h1] at h
  | some hi =>
    simp only [h1] at h
    cases h2 : byteAt buf (off + 1) with
    | none => simp [h2] at h
    | some lo =>
      simp only [h2, pure, Option.some.injEq] at h
      subst h
      have := hi.toNat_lt
      have := lo.toNat_lt
      omega

private theorem validQuestions_names_valid_and_fields_lt (buf : ByteArray) (off k : Nat)
    (entries : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hvq : ValidQuestions buf off k entries endOff) :
    ∀ e ∈ entries, Valid e.2.1 ∧ e.2.2.1 < 65536 ∧ e.2.2.2 < 65536 := by
  induction hvq with
  | zero => intro _ hx; cases hx
  | succ off k name p qtype qclass endOff rest hdec hqt hqc hrest ih =>
    intro e he
    cases he with
    | head =>
      have hn : Valid name := decode_valid buf off name p ((decodeName_iff_Decodes buf off name p).mpr hdec)
      exact ⟨hn, u16At_lt_65536 buf p qtype hqt, u16At_lt_65536 buf (p + 2) qclass hqc⟩
    | tail _ hm => exact ih e hm

private theorem validRRs_names_valid_and_fields_lt (sec : Section) (buf : ByteArray) (off k : Nat)
    (entries : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hvrr : ValidRRs sec buf off k entries endOff) :
    ∀ e ∈ entries, Valid e.2.1 ∧ e.2.2.1 < 65536 ∧ e.2.2.2 < 65536 := by
  induction hvrr with
  | zero => intro _ hx; cases hx
  | succ off k name p rtype rclass rdlen endOff rest hdec hrt hrc hrd _ hrest ih =>
    intro e he
    cases he with
    | head =>
      have hn : Valid name := decode_valid buf off name p ((decodeName_iff_Decodes buf off name p).mpr hdec)
      exact ⟨hn, u16At_lt_65536 buf p rtype hrt, u16At_lt_65536 buf (p + 2) rclass hrc⟩
    | tail _ hm => exact ih e hm

/-- Every owner name returned by `parseMessage` satisfies `Valid`. -/
theorem parseMessage_valid_names (buf : ByteArray) (entries : List (Section × DomainName × Nat × Nat)) :
    parseMessage buf = some entries → ∀ e ∈ entries, Valid e.2.1 := by
  intro h e he
  rcases (parseMessage_iff_ValidMessage buf entries).mp h with
    ⟨_, _, _, _, _, _, _, _, qds, ans, nss, ars, _, _, _, _, hvq, hva, hvn, hvr, rfl⟩
  rcases List.mem_append.mp he with hq | hrest
  · exact (validQuestions_names_valid_and_fields_lt buf _ _ _ _ hvq e hq).1
  · rcases List.mem_append.mp hrest with ha | hrest2
    · exact (validRRs_names_valid_and_fields_lt .an buf _ _ _ _ hva e ha).1
    · rcases List.mem_append.mp hrest2 with hn | hr
      · exact (validRRs_names_valid_and_fields_lt .ns buf _ _ _ _ hvn e hn).1
      · exact (validRRs_names_valid_and_fields_lt .ar buf _ _ _ _ hvr e hr).1

/-- Every `rtype` and `rclass` returned by `parseMessage` is strictly less than 65536. -/
theorem parseMessage_rtypes_rclasses_lt (buf : ByteArray)
    (entries : List (Section × DomainName × Nat × Nat)) :
    parseMessage buf = some entries →
    ∀ e ∈ entries, e.2.2.1 < 65536 ∧ e.2.2.2 < 65536 := by
  intro h e he
  rcases (parseMessage_iff_ValidMessage buf entries).mp h with
    ⟨_, _, _, _, _, _, _, _, qds, ans, nss, ars, _, _, _, _, hvq, hva, hvn, hvr, rfl⟩
  rcases List.mem_append.mp he with hq | hrest
  · exact (validQuestions_names_valid_and_fields_lt buf _ _ _ _ hvq e hq).2
  · rcases List.mem_append.mp hrest with ha | hrest2
    · exact (validRRs_names_valid_and_fields_lt .an buf _ _ _ _ hva e ha).2
    · rcases List.mem_append.mp hrest2 with hn | hr
      · exact (validRRs_names_valid_and_fields_lt .ns buf _ _ _ _ hvn e hn).2
      · exact (validRRs_names_valid_and_fields_lt .ar buf _ _ _ _ hvr e hr).2

/-- Messages shorter than the 12-byte DNS header are always rejected. -/
theorem parseMessage_header_too_short (buf : ByteArray) :
    buf.size < 12 → parseMessage buf = none := by
  intro h
  unfold parseMessage
  simp [h]

private theorem readBytes_prefix_agree (b1 b2 : ByteArray) (p k : Nat) (ls : List UInt8)
    (hk : p + k ≤ b1.size)
    (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i) :
    readBytes b1 p k = some ls → readBytes b2 p k = some ls := by
  induction k generalizing p ls with
  | zero => intro h; exact h
  | succ k ih =>
    intro h
    simp only [readBytes_succ, bind, Option.bind] at h ⊢
    cases hb : byteAt b1 p with
    | none => simp [hb] at h
    | some x =>
      simp only [hb] at h
      have hxb2 : byteAt b2 p = some x := (hagree p (by omega)).symm.trans hb
      rw [hxb2]
      cases hr : readBytes b1 (p + 1) k with
      | none => simp [hr] at h
      | some rest =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        rw [ih (p + 1) rest (by omega) hr]
        rfl

private theorem decodesAt_prefix_keep_limit (b1 b2 : ByteArray) (limit start p : Nat)
    (n : DomainName) (e : Nat)
    (hlim1 : limit ≤ b1.size) (hlim2 : limit ≤ b2.size)
    (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i)
    (hdec : DecodesAt b1 limit start p n e) :
    DecodesAt b2 limit start p n e := by
  induction hdec with
  | root limit' start' p' hlim hb =>
    exact DecodesAt.root limit' start' p' hlim ((hagree p' (by omega)).symm.trans hb)
  | label limit' start' p' b l rest endOff hlim hb hb0 hb64 hplim hread _ hwire ih =>
    have hb2 : byteAt b2 p' = some b := (hagree p' (by omega)).symm.trans hb
    have hread2 : readBytes b2 (p' + 1) b.toNat = some l :=
      readBytes_prefix_agree b1 b2 (p' + 1) b.toNat l (by omega) hagree hread
    exact DecodesAt.label limit' start' p' b l rest endOff hlim hb2 hb0 hb64 hplim hread2
      (ih hlim1 hlim2) hwire
  | ptr limit' start' p' b1' b2' t n e' hplim hb1 hb2 hb192 ht ht_lt _ ih =>
    have hb1_2 : byteAt b2 p' = some b1' := (hagree p' (by omega)).symm.trans hb1
    have hb2_2 : byteAt b2 (p' + 1) = some b2' := (hagree (p' + 1) (by omega)).symm.trans hb2
    have hmin1 : Nat.min limit' start' ≤ b1.size := Nat.le_trans (Nat.min_le_left _ _) hlim1
    have hmin2 : Nat.min limit' start' ≤ b2.size := Nat.le_trans (Nat.min_le_left _ _) hlim2
    exact DecodesAt.ptr limit' start' p' b1' b2' t n e' hplim hb1_2 hb2_2 hb192 ht ht_lt
      (ih hmin1 hmin2)

private theorem decodes_prefix_agree (b1 b2 : ByteArray) (off : Nat) (n : DomainName) (e : Nat)
    (hle : b1.size ≤ b2.size) (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i)
    (hdec : Decodes b1 off n e) : Decodes b2 off n e := by
  have hoff : off ≤ b1.size := by
    have := decodesAt_p_lt_end b1 b1.size off off n e hdec
    have := decodesAt_end_le_limit b1 b1.size off off n e hdec
    omega
  have hkeep := decodesAt_prefix_keep_limit b1 b2 b1.size off off n e (Nat.le_refl _) hle hagree hdec
  exact decodesAt_widen_limit b2 b1.size b2.size off off n e hkeep hoff hle

private theorem u16At_prefix_agree (b1 b2 : ByteArray) (off v : Nat)
    (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i)
    (hu : u16At b1 off = some v) : u16At b2 off = some v := by
  unfold u16At at hu ⊢
  simp only [bind, Option.bind] at hu ⊢
  cases h1 : byteAt b1 off with
  | none => simp [h1] at hu
  | some hi =>
    simp only [h1] at hu
    cases h2 : byteAt b1 (off + 1) with
    | none => simp [h2] at hu
    | some lo =>
      simp only [h2, pure, Option.some.injEq] at hu
      have hi_lt := byteAt_lt b1 off hi h1
      have lo_lt := byteAt_lt b1 (off + 1) lo h2
      rw [(hagree off hi_lt).symm.trans h1, (hagree (off + 1) lo_lt).symm.trans h2]
      simp [hu]

private theorem validQuestions_prefix_agree (b1 b2 : ByteArray) (off k : Nat)
    (qds : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hle : b1.size ≤ b2.size) (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i)
    (hvq : ValidQuestions b1 off k qds endOff) :
    ValidQuestions b2 off k qds endOff := by
  induction hvq with
  | zero => exact ValidQuestions.zero _
  | succ off k name p qtype qclass endOff rest hdec hqt hqc hrest ih =>
    exact ValidQuestions.succ off k name p qtype qclass endOff rest
      (decodes_prefix_agree b1 b2 off name p hle hagree hdec)
      (u16At_prefix_agree b1 b2 p qtype hagree hqt)
      (u16At_prefix_agree b1 b2 (p + 2) qclass hagree hqc) ih

private theorem validRRs_prefix_agree (sec : Section) (b1 b2 : ByteArray) (off k : Nat)
    (rrs : List (Section × DomainName × Nat × Nat)) (endOff : Nat)
    (hle : b1.size ≤ b2.size) (hagree : ∀ i < b1.size, byteAt b1 i = byteAt b2 i)
    (hvrr : ValidRRs sec b1 off k rrs endOff) :
    ValidRRs sec b2 off k rrs endOff := by
  induction hvrr with
  | zero => exact ValidRRs.zero _
  | succ off k name p rtype rclass rdlen endOff rest hdec hrt hrc hrd hbound hrest ih =>
    exact ValidRRs.succ off k name p rtype rclass rdlen endOff rest
      (decodes_prefix_agree b1 b2 off name p hle hagree hdec)
      (u16At_prefix_agree b1 b2 p rtype hagree hrt)
      (u16At_prefix_agree b1 b2 (p + 2) rclass hagree hrc)
      (u16At_prefix_agree b1 b2 (p + 8) rdlen hagree hrd)
      (Nat.le_trans hbound hle) ih

private theorem validQuestions_deterministic (buf : ByteArray) (off k : Nat)
    (q1 q2 : List (Section × DomainName × Nat × Nat)) (e1 e2 : Nat)
    (h1 : ValidQuestions buf off k q1 e1) (h2 : ValidQuestions buf off k q2 e2) :
    q1 = q2 ∧ e1 = e2 := by
  induction h1 generalizing q2 e2 with
  | zero => cases h2; exact ⟨rfl, rfl⟩
  | succ off k name p qtype qclass endOff rest hdec hqt hqc hrest ih =>
    cases h2 with
    | succ _ _ name2 p2 qtype2 qclass2 _ rest2 hdec2 hqt2 hqc2 hrest2 =>
      have hdet := decodesAt_deterministic_across_limits buf buf.size buf.size off off name name2 p p2 hdec hdec2
      rcases hdet with ⟨rfl, rfl⟩
      rw [hqt] at hqt2; cases hqt2
      rw [hqc] at hqc2; cases hqc2
      have hih := ih rest2 e2 hrest2
      exact ⟨congrArg _ hih.1, hih.2⟩

private theorem validRRs_deterministic (sec : Section) (buf : ByteArray) (off k : Nat)
    (r1 r2 : List (Section × DomainName × Nat × Nat)) (e1 e2 : Nat)
    (h1 : ValidRRs sec buf off k r1 e1) (h2 : ValidRRs sec buf off k r2 e2) :
    r1 = r2 ∧ e1 = e2 := by
  induction h1 generalizing r2 e2 with
  | zero => cases h2; exact ⟨rfl, rfl⟩
  | succ off k name p rtype rclass rdlen endOff rest hdec hrt hrc hrd hbound hrest ih =>
    cases h2 with
    | succ _ _ name2 p2 rtype2 rclass2 rdlen2 _ rest2 hdec2 hrt2 hrc2 hrd2 hbound2 hrest2 =>
      have hdet := decodesAt_deterministic_across_limits buf buf.size buf.size off off name name2 p p2 hdec hdec2
      rcases hdet with ⟨rfl, rfl⟩
      rw [hrt] at hrt2; cases hrt2
      rw [hrc] at hrc2; cases hrc2
      rw [hrd] at hrd2; cases hrd2
      have hih := ih rest2 e2 hrest2
      exact ⟨congrArg _ hih.1, hih.2⟩

-- Proof by contradiction: lifts `ValidMessage` from `buf` onto `buf ++ extra` via prefix
-- agreement, then determinism (`validQuestions_deterministic`, `validRRs_deterministic`) forces
-- `buf.size = buf.size + extra.length`, contradicting `extra ≠ []`.
/-- Appending any non-empty trailing bytes to a valid message causes `parseMessage` to reject it. -/
theorem parseMessage_trailing_bytes (buf : ByteArray)
    (entries : List (Section × DomainName × Nat × Nat)) (extra : List UInt8) :
    parseMessage buf = some entries → extra ≠ [] →
    parseMessage ⟨buf.data ++ extra.toArray⟩ = none := by
  intro h hextra
  rcases (parseMessage_iff_ValidMessage buf entries).mp h with
    ⟨_, qdCount, anCount, nsCount, arCount, p1, p2, p3, qds, ans, nss, ars,
      hqd, han, hns, har, hvq, hva, hvn, hvr, _⟩
  let b2 : ByteArray := ⟨buf.data ++ extra.toArray⟩
  have hb2_sz : b2.size = buf.size + extra.length := by
    simp only [b2, ByteArray.size, Array.size_append, List.size_toArray]
  have hle : buf.size ≤ b2.size := by omega
  have hagree : ∀ i < buf.size, byteAt buf i = byteAt b2 i := by
    intro i hi
    unfold byteAt
    have hi2 : i < b2.size := by omega
    rw [getElem?_pos buf i hi, getElem?_pos b2 i hi2]
    change some buf.data[i] = some (buf.data ++ extra.toArray)[i]
    rw [Array.getElem_append_left hi]
  cases h2 : parseMessage b2 with
  | none => rfl
  | some entries2 =>
    rcases (parseMessage_iff_ValidMessage b2 entries2).mp h2 with
      ⟨_, qd2, an2, ns2, ar2, p1', p2', p3', qds2, ans2, nss2, ars2,
        hqd2, han2, hns2, har2, hvq2, hva2, hvn2, hvr2, _⟩
    have hqd_eq : qdCount = qd2 := Option.some.inj ((u16At_prefix_agree buf b2 4 qdCount hagree hqd).symm.trans hqd2)
    have han_eq : anCount = an2 := Option.some.inj ((u16At_prefix_agree buf b2 6 anCount hagree han).symm.trans han2)
    have hns_eq : nsCount = ns2 := Option.some.inj ((u16At_prefix_agree buf b2 8 nsCount hagree hns).symm.trans hns2)
    have har_eq : arCount = ar2 := Option.some.inj ((u16At_prefix_agree buf b2 10 arCount hagree har).symm.trans har2)
    subst hqd_eq han_eq hns_eq har_eq
    have hvq1' := validQuestions_prefix_agree buf b2 12 qdCount qds p1 hle hagree hvq
    rcases validQuestions_deterministic b2 12 qdCount qds qds2 p1 p1' hvq1' hvq2 with ⟨_, hp1⟩
    subst hp1
    have hva1' := validRRs_prefix_agree .an buf b2 p1 anCount ans p2 hle hagree hva
    rcases validRRs_deterministic .an b2 p1 anCount ans ans2 p2 p2' hva1' hva2 with ⟨_, hp2⟩
    subst hp2
    have hvn1' := validRRs_prefix_agree .ns buf b2 p2 nsCount nss p3 hle hagree hvn
    rcases validRRs_deterministic .ns b2 p2 nsCount nss nss2 p3 p3' hvn1' hvn2 with ⟨_, hp3⟩
    subst hp3
    have hvr1' := validRRs_prefix_agree .ar buf b2 p3 arCount ars buf.size hle hagree hvr
    rcases validRRs_deterministic .ar b2 p3 arCount ars ars2 buf.size b2.size hvr1' hvr2 with ⟨_, hend⟩
    have hex : 0 < extra.length := List.length_pos_iff.mpr hextra
    omega

-- Case-splits on `k < 12` (header too short) vs `12 ≤ k < buf.size`: in the second branch,
-- lifts a hypothetical `ValidMessage` on the `k`-byte prefix onto `buf` and derives `k = buf.size`.
/-- Truncating a valid message to any strict prefix `k < buf.size` causes `parseMessage` to reject it. -/
theorem parseMessage_truncated (buf : ByteArray)
    (entries : List (Section × DomainName × Nat × Nat)) (k : Nat) :
    parseMessage buf = some entries → k < buf.size →
    parseMessage (buf.extract 0 k) = none := by
  intro h hk
  by_cases hk12 : k < 12
  · apply parseMessage_header_too_short
    rw [ByteArray.size_extract]
    omega
  · rcases (parseMessage_iff_ValidMessage buf entries).mp h with
      ⟨_, qdCount, anCount, nsCount, arCount, p1, p2, p3, qds, ans, nss, ars,
        hqd, han, hns, har, hvq, hva, hvn, hvr, _⟩
    let b1 := buf.extract 0 k
    have hb1_sz : b1.size = k := by
      simp [b1, ByteArray.size_extract]
      omega
    have hle : b1.size ≤ buf.size := by omega
    have hagree : ∀ i < b1.size, byteAt b1 i = byteAt buf i := by
      intro i hi
      unfold byteAt
      have hi2 : i < buf.size := by omega
      rw [getElem?_pos b1 i hi, getElem?_pos buf i hi2]
      have hex := ByteArray.getElem_extract (i := i) (b := buf) (start := 0) (stop := k) hi
      simp only [Nat.zero_add] at hex
      exact congrArg some hex
    cases h1 : parseMessage b1 with
    | none => rfl
    | some entries1 =>
      rcases (parseMessage_iff_ValidMessage b1 entries1).mp h1 with
        ⟨_, qd1, an1, ns1, ar1, p1', p2', p3', qds1, ans1, nss1, ars1,
          hqd1, han1, hns1, har1, hvq1, hva1, hvn1, hvr1, _⟩
      have hqd_eq : qd1 = qdCount := Option.some.inj ((u16At_prefix_agree b1 buf 4 qd1 hagree hqd1).symm.trans hqd)
      have han_eq : an1 = anCount := Option.some.inj ((u16At_prefix_agree b1 buf 6 an1 hagree han1).symm.trans han)
      have hns_eq : ns1 = nsCount := Option.some.inj ((u16At_prefix_agree b1 buf 8 ns1 hagree hns1).symm.trans hns)
      have har_eq : ar1 = arCount := Option.some.inj ((u16At_prefix_agree b1 buf 10 ar1 hagree har1).symm.trans har)
      subst hqd_eq han_eq hns_eq har_eq
      have hvq1' := validQuestions_prefix_agree b1 buf 12 qd1 qds1 p1' hle hagree hvq1
      rcases validQuestions_deterministic buf 12 qd1 qds1 qds p1' p1 hvq1' hvq with ⟨_, hp1⟩
      subst hp1
      have hva1' := validRRs_prefix_agree .an b1 buf p1' an1 ans1 p2' hle hagree hva1
      rcases validRRs_deterministic .an buf p1' an1 ans1 ans p2' p2 hva1' hva with ⟨_, hp2⟩
      subst hp2
      have hvn1' := validRRs_prefix_agree .ns b1 buf p2' ns1 nss1 p3' hle hagree hvn1
      rcases validRRs_deterministic .ns buf p2' ns1 nss1 nss p3' p3 hvn1' hvn with ⟨_, hp3⟩
      subst hp3
      have hvr1' := validRRs_prefix_agree .ar b1 buf p3' ar1 ars1 b1.size hle hagree hvr1
      rcases validRRs_deterministic .ar buf p3' ar1 ars1 ars b1.size buf.size hvr1' hvr with ⟨_, hend⟩
      omega

end DnsCompress
