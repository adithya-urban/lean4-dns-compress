import DnsCompress.Name
import DnsCompress.Codec
import DnsCompress.Text
import DnsCompress.Proofs

namespace DnsCompress
namespace Name

private theorem foldl_append_toList (acc : String) (ss : List String) :
    (ss.foldl (· ++ ·) acc).toList = acc.toList ++ ss.flatMap String.toList := by
  induction ss generalizing acc with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih (acc ++ s), String.toList_append, List.append_assoc]

private theorem toList_join (ss : List String) :
    (String.join ss).toList = ss.flatMap String.toList := by
  change (ss.foldl (· ++ ·) "").toList = ss.flatMap String.toList
  rw [foldl_append_toList]
  simp

private theorem char_ofNat_toNat {n : Nat} (h : n < 128) : (Char.ofNat n).toNat = n := by
  have hval : Nat.isValidChar n := Or.inl (by omega)
  change (Char.ofNat n).val.toNat = n
  dsimp only [Char.ofNat]
  simp only [hval, ↓reduceDIte, Char.ofNatAux, UInt32.toNat]
  rfl

private theorem utf8EncodeChar_ascii_len {c : Char} (h : c.toNat < 128) :
    (String.utf8EncodeChar c).length = 1 := by
  have h0 : c.val.toNat ≤ 127 := Nat.le_of_lt_succ h
  dsimp only [String.utf8EncodeChar]
  simp only [h0, ↓reduceIte, List.length_singleton]

private theorem utf8EncodeChar_pos (c : Char) : 1 ≤ (String.utf8EncodeChar c).length := by
  dsimp only [String.utf8EncodeChar]
  by_cases h1 : c.val.toNat ≤ 127
  · simp only [h1, ↓reduceIte, List.length_singleton]; omega
  · by_cases h2 : c.val.toNat ≤ 2047
    · simp only [h1, ↓reduceIte, h2, List.length_cons, List.length_nil]; omega
    · by_cases h3 : c.val.toNat ≤ 65535
      · simp only [h1, ↓reduceIte, h2, h3, List.length_cons, List.length_nil]; omega
      · simp only [h1, ↓reduceIte, h2, h3, List.length_cons, List.length_nil]; omega

private theorem list_length_le_utf8Encode_size (cs : List Char) :
    cs.length ≤ cs.utf8Encode.size := by
  induction cs with
  | nil => simp [List.utf8Encode]
  | cons c rest ih =>
    simp only [List.utf8Encode, List.flatMap_cons, List.size_toByteArray,
      List.length_cons, List.length_append] at ih ⊢
    have hpos := utf8EncodeChar_pos c
    omega

private theorem utf8Encode_ascii_size (cs : List Char)
    (h : ∀ c ∈ cs, c.toNat < 128) : cs.utf8Encode.size = cs.length := by
  induction cs with
  | nil => simp [List.utf8Encode]
  | cons c rest ih =>
    have hc : c.toNat < 128 := h c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.toNat < 128 := fun x hx => h x (List.mem_cons_of_mem c hx)
    simp only [List.utf8Encode, List.flatMap_cons, List.size_toByteArray,
      List.length_append, List.length_cons] at ih ⊢
    rw [utf8EncodeChar_ascii_len hc, ih hrest]
    omega

private theorem utf8ByteSize_eq_length_of_ascii (s : String)
    (h : ∀ c ∈ s.toList, c.toNat < 128) : s.utf8ByteSize = s.toList.length := by
  have hs : s = String.ofList s.toList := s.ofList_toList.symm
  conv => lhs; rw [hs]
  rw [String.utf8ByteSize, String.toByteArray_ofList]
  exact utf8Encode_ascii_size s.toList h

private theorem toList_length_le_utf8ByteSize (s : String) :
    s.toList.length ≤ s.utf8ByteSize := by
  have hs : s = String.ofList s.toList := s.ofList_toList.symm
  conv => rhs; rw [hs]
  rw [String.utf8ByteSize, String.toByteArray_ofList]
  exact list_length_le_utf8Encode_size s.toList

private theorem sumLens_eq_length_add_sum (n : DomainName) :
    sumLens n = n.length + (n.map List.length).sum := by
  induction n with
  | nil => simp [sumLens]
  | cons l rest ih =>
    unfold sumLens at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem parseChars_length_bound (cs : List Char) (cur : List UInt8) (acc : List Label)
    (n : DomainName) (h : parseChars cs cur acc = some n) :
    cs.length + 4 * cur.length + 4 * (acc.map List.length).sum + acc.length ≤
      4 * (n.map List.length).sum + n.length := by
  fun_induction parseChars cs cur acc
  · rename_i cur' acc' hemp
    simp only [Option.some.injEq] at h
    subst h
    have hcur0 : cur'.length = 0 := List.length_eq_zero_iff.mpr (by simpa using hemp)
    simp only [List.length_nil, hcur0, List.map_reverse, List.sum_reverse, List.length_reverse]
    omega
  · cases h
  · cases h
  · rename_i ih
    have hih := ih h
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_reverse] at hih ⊢
    omega
  · cases h
  · rename_i ih
    have hih := ih h
    simp only [List.length_cons] at hih ⊢
    omega
  · rename_i ih
    have hih := ih h
    simp only [List.length_cons] at hih ⊢
    omega
  · cases h
  · rename_i ih
    have hih := ih h
    simp only [List.length_cons] at hih ⊢
    omega
  · cases h
  · cases h
  · rename_i ih
    have hih := ih h
    simp only [List.length_cons] at hih ⊢
    omega
  · cases h

theorem utf8ByteSize_le_of_valid_parse (s : String) (n : DomainName)
    (hp : parseChars s.toList [] [] = some n) (hv : Valid n) :
    s.toList.length ≤ 1016 := by
  have hlen := parseChars_length_bound s.toList [] [] n hp
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hlen
  have hw := hv.2
  unfold wireLen at hw
  rw [sumLens_eq_length_add_sum] at hw
  omega

theorem ofText?_valid (s : String) (n : DomainName) :
    ofText? s = some n → Valid n := by
  intro h
  unfold ofText? at h
  split at h
  · simp only [Option.some.injEq] at h
    cases h
    constructor
    · intro _ hx; cases hx
    · unfold wireLen sumLens; simp
  · split at h
    · contradiction
    · simp only [bind, Option.bind] at h
      cases hp : parseChars s.toList [] [] with
      | none => simp [hp] at h
      | some m =>
        simp only [hp] at h
        split at h
        · rename_i hval
          simp only [Option.some.injEq] at h
          subst h
          exact (isValidBool_iff_Valid m).mp hval
        · contradiction

private theorem formatByte_ascii (b : UInt8) :
    ∀ c ∈ (formatByte b).toList, c.toNat < 128 := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold formatByte
  dsimp only
  split
  · rename_i hesc
    have h128 : b.toNat < 128 := by
      unfold isEscapedChar at hesc
      simp only [Bool.or_eq_true, beq_iff_eq] at hesc
      omega
    rw [String.toList_ofList]
    intro c hc
    cases hc with
    | head => decide
    | tail _ hc =>
      cases hc with
      | head => rw [char_ofNat_toNat h128]; exact h128
      | tail _ hc => cases hc
  · split
    · rw [String.toList_ofList]
      intro c hc
      cases hc with
      | head => decide
      | tail _ hc =>
        cases hc with
        | head =>
          have : 0x30 + b.toNat / 100 < 128 := by omega
          rw [char_ofNat_toNat this]; exact this
        | tail _ hc =>
          cases hc with
          | head =>
            have : 0x30 + (b.toNat / 10) % 10 < 128 := by omega
            rw [char_ofNat_toNat this]; exact this
          | tail _ hc =>
            cases hc with
            | head =>
              have : 0x30 + b.toNat % 10 < 128 := by omega
              rw [char_ofNat_toNat this]; exact this
            | tail _ hc => cases hc
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hrange
      have h128 : b.toNat < 128 := by omega
      rw [String.toList_singleton]
      intro c hc
      cases hc with
      | head => rw [char_ofNat_toNat h128]; exact h128
      | tail _ hc => cases hc

private theorem formatByte_length_le (b : UInt8) :
    (formatByte b).toList.length ≤ 4 := by
  unfold formatByte
  dsimp only
  split
  · rw [String.toList_ofList]; simp
  · split
    · rw [String.toList_ofList]; simp
    · rw [String.toList_singleton]; simp

private theorem formatByte_nonempty_ne_dot (b : UInt8) :
    ∃ c cs, (formatByte b).toList = c :: cs ∧ c ≠ '.' := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold formatByte
  dsimp only
  split
  · rw [String.toList_ofList]
    exact ⟨'\\', [Char.ofNat b.toNat], rfl, by decide⟩
  · split
    · rw [String.toList_ofList]
      exact ⟨'\\', _, rfl, by decide⟩
    · rename_i hesc hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hrange
      have hne : b.toNat ≠ 0x2E := by
        intro heq
        apply hesc
        unfold isEscapedChar
        simp [heq]
      have h128 : b.toNat < 128 := by omega
      rw [String.toList_singleton]
      refine ⟨Char.ofNat b.toNat, [], rfl, ?_⟩
      intro hdot
      have := congrArg Char.toNat hdot
      rw [char_ofNat_toNat h128] at this
      exact hne (by simpa using this)

private theorem formatLabel_ascii (l : Label) :
    ∀ c ∈ (formatLabel l).toList, c.toNat < 128 := by
  unfold formatLabel
  rw [toList_join]
  intro c hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨s, hs, hc⟩
  rw [List.mem_map] at hs
  rcases hs with ⟨b, _, rfl⟩
  exact formatByte_ascii b c hc

private theorem formatLabel_length_le (l : Label) :
    (formatLabel l).toList.length ≤ 4 * l.length := by
  unfold formatLabel
  rw [toList_join]
  induction l with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have hb := formatByte_length_le b
    omega

private theorem toText_ascii (n : DomainName) :
    ∀ c ∈ (toText n).toList, c.toNat < 128 := by
  cases n with
  | nil =>
    simp only [toText]
    intro c hc
    have hdot : (".").toList = ['.'] := rfl
    rw [hdot] at hc
    cases hc with
    | head => decide
    | tail _ hc => cases hc
  | cons l rest =>
    simp only [toText]
    rw [toList_join]
    intro c hc
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨s, hs, hc⟩
    rw [List.mem_map] at hs
    rcases hs with ⟨lab, _, rfl⟩
    rw [String.toList_append] at hc
    rcases List.mem_append.mp hc with hl | hdot
    · exact formatLabel_ascii lab c hl
    · have : (".").toList = ['.'] := rfl
      rw [this] at hdot
      cases hdot with
      | head => decide
      | tail _ h => cases h

private theorem toText_length_le (n : DomainName) (hv : Valid n) :
    (toText n).toList.length ≤ 1016 := by
  cases n with
  | nil =>
    have hdot : (toText []).toList = ['.'] := rfl
    rw [hdot]; decide
  | cons l rest =>
    have hw := hv.2
    unfold wireLen at hw
    rw [sumLens_eq_length_add_sum] at hw
    have hlen : (toText (l :: rest)).toList.length ≤
        4 * ((l :: rest).map List.length).sum + (l :: rest).length := by
      simp only [toText]
      rw [toList_join]
      clear hv hw
      induction (l :: rest) with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.flatMap_cons, List.length_append, String.toList_append,
          List.sum_cons, List.length_cons]
        have hx := formatLabel_length_le x
        have hdot : (".").toList.length = 1 := rfl
        omega
    omega

private theorem parseChars_formatByte (b : UInt8) (rest : List Char)
    (cur : List UInt8) (acc : List Label) :
    parseChars ((formatByte b).toList ++ rest) cur acc = parseChars rest (b :: cur) acc := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold formatByte
  dsimp only
  split
  · rename_i hesc
    have h128 : b.toNat < 128 := by
      unfold isEscapedChar at hesc
      simp only [Bool.or_eq_true, beq_iff_eq] at hesc
      omega
    have hnotdig : isAsciiDigit (Char.ofNat b.toNat) = false := by
      unfold isEscapedChar at hesc
      unfold isAsciiDigit
      simp only [Bool.or_eq_true, beq_iff_eq] at hesc
      have hchar : (Char.ofNat b.toNat).toNat = b.toNat := char_ofNat_toNat h128
      have h0 : ('0').toNat = 48 := rfl
      have h9 : ('9').toNat = 57 := rfl
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Char.not_le]
      change (Char.ofNat b.toNat).toNat < ('0').toNat ∨ ('9').toNat < (Char.ofNat b.toNat).toNat
      rw [hchar, h0, h9]; omega
    have hlt128 : (Char.ofNat b.toNat).toNat < 128 := by
      rw [char_ofNat_toNat h128]; exact h128
    have huint : UInt8.ofNat (Char.ofNat b.toNat).toNat = b := by
      rw [char_ofNat_toNat h128]
      exact UInt8.ofNat_toNat
    rw [String.toList_ofList]
    cases rest with
    | nil =>
      simp [parseChars, hnotdig, hlt128, huint]
    | cons d2 r2 =>
      cases r2 with
      | nil =>
        simp [parseChars, hnotdig, hlt128, huint]
      | cons d3 r3 =>
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold parseChars
        simp [hnotdig, hlt128, huint]
  · split
    · rename_i hesc hrange
      rw [String.toList_ofList]
      simp only [List.cons_append, List.nil_append]
      have h0 : ('0').toNat = 48 := rfl
      have h9 : ('9').toNat = 57 := rfl
      have hc1 : 48 + b.toNat / 100 < 128 := by omega
      have hc2 : 48 + (b.toNat / 10) % 10 < 128 := by omega
      have hc3 : 48 + b.toNat % 10 < 128 := by omega
      have hd1 : isAsciiDigit (Char.ofNat (48 + b.toNat / 100)) = true := by
        unfold isAsciiDigit
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        change ('0').toNat ≤ (Char.ofNat (48 + b.toNat / 100)).toNat ∧
          (Char.ofNat (48 + b.toNat / 100)).toNat ≤ ('9').toNat
        rw [char_ofNat_toNat hc1, h0, h9]; omega
      have hd2 : isAsciiDigit (Char.ofNat (48 + (b.toNat / 10) % 10)) = true := by
        unfold isAsciiDigit
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        change ('0').toNat ≤ (Char.ofNat (48 + (b.toNat / 10) % 10)).toNat ∧
          (Char.ofNat (48 + (b.toNat / 10) % 10)).toNat ≤ ('9').toNat
        rw [char_ofNat_toNat hc2, h0, h9]; omega
      have hd3 : isAsciiDigit (Char.ofNat (48 + b.toNat % 10)) = true := by
        unfold isAsciiDigit
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        change ('0').toNat ≤ (Char.ofNat (48 + b.toNat % 10)).toNat ∧
          (Char.ofNat (48 + b.toNat % 10)).toNat ≤ ('9').toNat
        rw [char_ofNat_toNat hc3, h0, h9]; omega
      have hv1 : digitVal (Char.ofNat (48 + b.toNat / 100)) = b.toNat / 100 := by
        unfold digitVal; rw [char_ofNat_toNat hc1, h0]; omega
      have hv2 : digitVal (Char.ofNat (48 + (b.toNat / 10) % 10)) = (b.toNat / 10) % 10 := by
        unfold digitVal; rw [char_ofNat_toNat hc2, h0]; omega
      have hv3 : digitVal (Char.ofNat (48 + b.toNat % 10)) = b.toNat % 10 := by
        unfold digitVal; rw [char_ofNat_toNat hc3, h0]; omega
      have hval : digitVal (Char.ofNat (48 + b.toNat / 100)) * 100 +
          digitVal (Char.ofNat (48 + (b.toNat / 10) % 10)) * 10 +
          digitVal (Char.ofNat (48 + b.toNat % 10)) = b.toNat := by
        rw [hv1, hv2, hv3]; omega
      have hb255 : ¬b.toNat > 255 := by omega
      conv => lhs; unfold parseChars
      dsimp only
      simp only [hd1, hd2, hd3, Bool.and_self, ↓reduceIte, hval, UInt8.ofNat_toNat, hb255]
    · rename_i hesc hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hrange
      have h128 : b.toNat < 128 := by omega
      have hne_dot : Char.ofNat b.toNat ≠ '.' := by
        intro heq
        apply hesc
        unfold isEscapedChar
        have := congrArg Char.toNat heq
        rw [char_ofNat_toNat h128] at this
        have hdot : ('.').toNat = 0x2E := rfl
        simp [this, hdot]
      have hne_bs : Char.ofNat b.toNat ≠ '\\' := by
        intro heq
        apply hesc
        unfold isEscapedChar
        have := congrArg Char.toNat heq
        rw [char_ofNat_toNat h128] at this
        have hbs : ('\\').toNat = 0x5C := rfl
        simp [this, hbs]
      have hlt128 : (Char.ofNat b.toNat).toNat < 128 := by
        rw [char_ofNat_toNat h128]; exact h128
      have huint : UInt8.ofNat (Char.ofNat b.toNat).toNat = b := by
        rw [char_ofNat_toNat h128]
        exact UInt8.ofNat_toNat
      rw [String.toList_singleton]
      simp only [List.singleton_append]
      conv => lhs; unfold parseChars
      simp [hne_bs, hlt128, huint]

private theorem parseChars_formatLabel (l : Label) (rest : List Char)
    (cur : List UInt8) (acc : List Label) :
    parseChars ((formatLabel l).toList ++ rest) cur acc =
      parseChars rest (l.reverse ++ cur) acc := by
  unfold formatLabel
  rw [toList_join]
  induction l generalizing cur with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, List.reverse_cons]
    rw [parseChars_formatByte, ih (b :: cur)]
    simp

private theorem parseChars_toText_labels (n : DomainName) (rest : List Char)
    (acc : List Label) (hn : ∀ l ∈ n, 0 < l.length) :
    parseChars ((n.flatMap (fun l => (formatLabel l ++ ".").toList)) ++ rest) [] acc =
      parseChars rest [] (n.reverse ++ acc) := by
  induction n generalizing acc with
  | nil => simp
  | cons l ls ih =>
    have hl : 0 < l.length := hn l List.mem_cons_self
    have hls : ∀ x ∈ ls, 0 < x.length := fun x hx => hn x (List.mem_cons_of_mem l hx)
    simp only [List.flatMap_cons, List.append_assoc]
    rw [String.toList_append, List.append_assoc, parseChars_formatLabel]
    have hdot : (".").toList = ['.'] := rfl
    rw [hdot, List.singleton_append]
    have hl_ne : l ≠ [] := List.ne_nil_of_length_pos hl
    conv => lhs; unfold parseChars
    simp only [List.append_nil, List.isEmpty_iff, List.reverse_eq_nil_iff, hl_ne, ↓reduceIte,
      List.reverse_reverse]
    rw [ih (l :: acc) hls]
    simp

theorem ofText?_toText (n : DomainName) (hv : Valid n) :
    ofText? (toText n) = some n := by
  cases n with
  | nil => rfl
  | cons l rest =>
    have hl : 0 < l.length := (hv.1 l List.mem_cons_self).1
    have hlabs : ∀ x ∈ l :: rest, 0 < x.length := fun x hx => (hv.1 x hx).1
    have hfirst : ∃ c cs, (toText (l :: rest)).toList = c :: cs ∧ c ≠ '.' := by
      cases l with
      | nil => simp at hl
      | cons b bs =>
        rcases formatByte_nonempty_ne_dot b with ⟨c, cs, hfmt, hcne⟩
        simp only [toText, List.map_cons, toList_join, List.flatMap_cons, String.toList_append]
        unfold formatLabel
        rw [toList_join]
        simp only [List.map_cons, List.flatMap_cons, List.append_assoc, hfmt, List.cons_append]
        exact ⟨c, _, rfl, hcne⟩
    have hne_dot : (toText (l :: rest) == ".") = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro heq
      rcases hfirst with ⟨c, cs, hlist, hcne⟩
      rw [heq] at hlist
      have hdot : (".").toList = ['.'] := rfl
      rw [hdot] at hlist
      cases hlist
      exact hcne rfl
    have hne_empty : (toText (l :: rest)).isEmpty = false := by
      rcases hfirst with ⟨c, cs, hlist, _⟩
      rw [Bool.eq_false_iff]
      intro hemp
      have hsz : (toText (l :: rest)).utf8ByteSize = 0 := by
        simp [String.isEmpty] at hemp
        simp [String.utf8ByteSize, hemp]
      have hlen := toList_length_le_utf8ByteSize (toText (l :: rest))
      rw [hlist, hsz] at hlen
      simp at hlen
    have hutf8 : (toText (l :: rest)).utf8ByteSize ≤ 1016 := by
      rw [utf8ByteSize_eq_length_of_ascii _ (toText_ascii _)]
      exact toText_length_le _ hv
    have hnotgt : ¬(toText (l :: rest)).utf8ByteSize > 1016 := by omega
    have hparse : parseChars (toText (l :: rest)).toList [] [] = some (l :: rest) := by
      simp only [toText]
      rw [toList_join]
      have hflat : ((l :: rest).map (fun lab => formatLabel lab ++ ".")).flatMap String.toList =
          ((l :: rest).flatMap (fun lab => (formatLabel lab ++ ".").toList)) ++ [] := by
        rw [List.append_nil, List.flatMap_map]
      rw [hflat, parseChars_toText_labels (l :: rest) [] [] hlabs]
      simp [parseChars]
    unfold ofText?
    simp only [hne_dot, Bool.false_eq_true, ↓reduceIte, hne_empty, hnotgt,
      bind, Option.bind, hparse]
    have hvalBool : isValidBool (l :: rest) = true := (isValidBool_iff_Valid (l :: rest)).mpr hv
    simp [hvalBool]

theorem toText_injective_on_Valid (n1 n2 : DomainName) :
    Valid n1 → Valid n2 → toText n1 = toText n2 → n1 = n2 := by
  intro h1 h2 heq
  have o1 := ofText?_toText n1 h1
  have o2 := ofText?_toText n2 h2
  exact Option.some.inj (o1.symm.trans (by rw [heq, o2]))

theorem encodeName_ofText? (s : String) (n : DomainName) :
    ofText? s = some n →
    ∃ bs, encodeName n = some bs ∧ decodeName ⟨bs.toArray⟩ 0 = some (n, bs.length) := by
  intro h
  have hv : Valid n := ofText?_valid s n h
  rcases encodeName_complete n hv with ⟨bs, hbs⟩
  have hrt := roundtrip n bs hbs [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hrt
  exact ⟨bs, hbs, hrt⟩

theorem ofText?_toText_decode (buf : ByteArray) (off : Nat) (n : DomainName) (e : Nat) :
    decodeName buf off = some (n, e) → ofText? (toText n) = some n := by
  intro h
  exact ofText?_toText n (decode_valid buf off n e h)

#print axioms utf8ByteSize_le_of_valid_parse
#print axioms ofText?_valid
#print axioms ofText?_toText
#print axioms toText_injective_on_Valid
#print axioms encodeName_ofText?
#print axioms ofText?_toText_decode

end Name
end DnsCompress
