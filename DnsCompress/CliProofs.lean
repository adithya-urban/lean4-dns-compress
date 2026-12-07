import DnsCompress.Cli
import DnsCompress.Proofs
import DnsCompress.TextProofs
import DnsCompress.MessageProofs

namespace DnsCompress
namespace Cli

private theorem hexDigit?_lt (c : Char) (d : Nat) (h : hexDigit? c = some d) : d < 16 := by
  unfold hexDigit? at h
  split at h
  · rename_i h09
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h09
    cases h
    have : '0'.toNat = 48 := rfl
    have : '9'.toNat = 57 := rfl
    have hc1 : '0'.toNat ≤ c.toNat := h09.1
    have hc2 : c.toNat ≤ '9'.toNat := h09.2
    omega
  · split at h
    · rename_i haf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haf
      cases h
      have : 'a'.toNat = 97 := rfl
      have : 'f'.toNat = 102 := rfl
      have hc1 : 'a'.toNat ≤ c.toNat := haf.1
      have hc2 : c.toNat ≤ 'f'.toNat := haf.2
      omega
    · split at h
      · rename_i hAF
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAF
        cases h
        have : 'A'.toNat = 65 := rfl
        have : 'F'.toNat = 70 := rfl
        have hc1 : 'A'.toNat ≤ c.toNat := hAF.1
        have hc2 : c.toNat ≤ 'F'.toNat := hAF.2
        omega
      · cases h

theorem hexDigit?_hexChar (n : Nat) (hn : n < 16) : hexDigit? (hexChar n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => omega

private def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + n - 10)

theorem hexDigit?_hexCharUpper (n : Nat) (hn : n < 16) :
    hexDigit? (hexCharUpper n) = some n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => omega

theorem hexDigit?_some_iff (c : Char) (d : Nat) :
    hexDigit? c = some d ↔
      (('0' ≤ c ∧ c ≤ '9' ∧ d = c.toNat - '0'.toNat) ∨
       ('a' ≤ c ∧ c ≤ 'f' ∧ d = c.toNat - 'a'.toNat + 10) ∨
       ('A' ≤ c ∧ c ≤ 'F' ∧ d = c.toNat - 'A'.toNat + 10)) := by
  unfold hexDigit?
  split
  · rename_i h09
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h09
    have hc1 : 48 ≤ c.toNat := h09.1
    have hc2 : c.toNat ≤ 57 := h09.2
    constructor
    · intro hd; cases hd; exact Or.inl ⟨h09.1, h09.2, rfl⟩
    · rintro (⟨_, _, rfl⟩ | ⟨haf1, _, _⟩ | ⟨hAF1, _, _⟩)
      · rfl
      · have : 97 ≤ c.toNat := haf1
        omega
      · have : 65 ≤ c.toNat := hAF1
        omega
  · rename_i hnot09
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnot09
    split
    · rename_i haf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haf
      have hc1 : 97 ≤ c.toNat := haf.1
      have hc2 : c.toNat ≤ 102 := haf.2
      constructor
      · intro hd; cases hd; exact Or.inr (Or.inl ⟨haf.1, haf.2, rfl⟩)
      · rintro (⟨h01, h02, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hAF2, _⟩)
        · have : c.toNat ≤ 57 := h02
          omega
        · rfl
        · have : c.toNat ≤ 70 := hAF2
          omega
    · rename_i hnotaf
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnotaf
      split
      · rename_i hAF
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAF
        have hc1 : 65 ≤ c.toNat := hAF.1
        have hc2 : c.toNat ≤ 70 := hAF.2
        constructor
        · intro hd; cases hd; exact Or.inr (Or.inr ⟨hAF.1, hAF.2, rfl⟩)
        · rintro (⟨_, h02, _⟩ | ⟨haf1, _, _⟩ | ⟨_, _, rfl⟩)
          · have : c.toNat ≤ 57 := h02
            omega
          · have : 97 ≤ c.toNat := haf1
            omega
          · rfl
      · rename_i hnotAF
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnotAF
        constructor
        · intro hd; cases hd
        · rintro (⟨h01, h02, _⟩ | ⟨haf1, haf2, _⟩ | ⟨hAF1, hAF2, _⟩)
          · exact False.elim (hnot09 h01 h02)
          · exact False.elim (hnotaf haf1 haf2)
          · exact False.elim (hnotAF hAF1 hAF2)

private theorem parseHexChars_bytes (bs : List UInt8) (acc : Array UInt8) :
    parseHexChars (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]) acc =
      some ⟨⟨acc.toList ++ bs⟩⟩ := by
  induction bs generalizing acc with
  | nil =>
    simp [parseHexChars]
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, parseHexChars]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hd1 : b.toNat / 16 < 16 := by omega
    have hd2 : b.toNat % 16 < 16 := by omega
    have h1 := hexDigit?_hexChar (b.toNat / 16) hd1
    have h2 := hexDigit?_hexChar (b.toNat % 16) hd2
    change (do
      let d1 ← hexDigit? (hexChar (b.toNat / 16))
      let d2 ← hexDigit? (hexChar (b.toNat % 16))
      parseHexChars (rest.flatMap fun (x : UInt8) => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])
        (acc.push (UInt8.ofNat (d1 * 16 + d2)))) = _
    rw [h1]
    dsimp only [bind, Option.bind]
    rw [h2]
    dsimp only [bind, Option.bind]
    have hbyte : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
      have hsum : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      rw [hsum, UInt8.ofNat_toNat]
    rw [hbyte, ih (acc.push b)]
    congr 1
    apply congrArg ByteArray.mk
    apply Array.ext'
    simp [Array.toList_push, List.append_assoc]

theorem parseHex_toHex (bs : List UInt8) :
    parseHex (toHex bs) = some ⟨bs.toArray⟩ := by
  unfold parseHex toHex
  rw [String.toList_ofList]
  have h := parseHexChars_bytes bs #[]
  simpa using h

private theorem parseHexChars_bytes_upper (bs : List UInt8) (acc : Array UInt8) :
    parseHexChars (bs.flatMap fun b => [hexCharUpper (b.toNat / 16), hexCharUpper (b.toNat % 16)]) acc =
      some ⟨⟨acc.toList ++ bs⟩⟩ := by
  induction bs generalizing acc with
  | nil =>
    simp [parseHexChars]
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, parseHexChars]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hd1 : b.toNat / 16 < 16 := by omega
    have hd2 : b.toNat % 16 < 16 := by omega
    have h1 := hexDigit?_hexCharUpper (b.toNat / 16) hd1
    have h2 := hexDigit?_hexCharUpper (b.toNat % 16) hd2
    change (do
      let d1 ← hexDigit? (hexCharUpper (b.toNat / 16))
      let d2 ← hexDigit? (hexCharUpper (b.toNat % 16))
      parseHexChars (rest.flatMap fun (x : UInt8) => [hexCharUpper (x.toNat / 16), hexCharUpper (x.toNat % 16)])
        (acc.push (UInt8.ofNat (d1 * 16 + d2)))) = _
    rw [h1]
    dsimp only [bind, Option.bind]
    rw [h2]
    dsimp only [bind, Option.bind]
    have hbyte : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
      have hsum : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      rw [hsum, UInt8.ofNat_toNat]
    rw [hbyte, ih (acc.push b)]
    congr 1
    apply congrArg ByteArray.mk
    apply Array.ext'
    simp [Array.toList_push, List.append_assoc]

theorem parseHex_toHexUpper (bs : List UInt8) :
    parseHex (String.ofList (bs.flatMap fun b => [hexCharUpper (b.toNat / 16), hexCharUpper (b.toNat % 16)])) =
      some ⟨bs.toArray⟩ := by
  unfold parseHex
  rw [String.toList_ofList]
  have h := parseHexChars_bytes_upper bs #[]
  simpa using h

private theorem parseHexChars_complete (cs : List Char) (acc : Array UInt8)
    (heven : cs.length % 2 = 0)
    (hdig : ∀ c ∈ cs, (hexDigit? c).isSome = true) :
    ∃ buf, parseHexChars cs acc = some buf := by
  match cs with
  | [] => exact ⟨⟨acc⟩, rfl⟩
  | [c] => simp at heven
  | c1 :: c2 :: rest =>
    have h1 : (hexDigit? c1).isSome = true := hdig c1 List.mem_cons_self
    have h2 : (hexDigit? c2).isSome = true := hdig c2 (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hd1 : hexDigit? c1 with
    | none => simp [hd1] at h1
    | some d1 =>
      cases hd2 : hexDigit? c2 with
      | none => simp [hd2] at h2
      | some d2 =>
        have hrest_dig : ∀ c ∈ rest, (hexDigit? c).isSome = true :=
          fun c hc => hdig c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hrest_even : rest.length % 2 = 0 := by simp at heven; omega
        rcases parseHexChars_complete rest (acc.push (UInt8.ofNat (d1 * 16 + d2))) hrest_even hrest_dig with
          ⟨buf, hbuf⟩
        exact ⟨buf, by simp only [parseHexChars, hd1, hd2, bind, Option.bind, hbuf]⟩

private theorem parseHexChars_only_digits (cs : List Char) (acc : Array UInt8) (buf : ByteArray)
    (h : parseHexChars cs acc = some buf) :
    ∀ c ∈ cs, (hexDigit? c).isSome = true := by
  induction cs, acc using parseHexChars.induct with
  | case1 acc => intro _ hc; cases hc
  | case2 acc _ => simp [parseHexChars] at h
  | case3 acc c1 c2 rest ih =>
    unfold parseHexChars at h
    cases hd1 : hexDigit? c1 with
    | none => simp [hd1] at h
    | some d1 =>
      cases hd2 : hexDigit? c2 with
      | none => simp [hd1, hd2] at h
      | some d2 =>
        simp only [hd1, hd2, bind, Option.bind] at h
        have hih := ih d1 d2 h
        intro c hc
        cases hc with
        | head => simp [hd1]
        | tail _ hc2 =>
          cases hc2 with
          | head => simp [hd2]
          | tail _ hrest => exact hih c hrest

private theorem parseHexChars_size (cs : List Char) (acc : Array UInt8) (buf : ByteArray)
    (h : parseHexChars cs acc = some buf) :
    2 * buf.size = 2 * acc.size + cs.length := by
  induction cs, acc using parseHexChars.induct with
  | case1 acc =>
    simp only [parseHexChars, Option.some.injEq] at h
    subst h
    simp [ByteArray.size]
  | case2 acc _ =>
    simp [parseHexChars] at h
  | case3 acc c1 c2 rest ih =>
    unfold parseHexChars at h
    cases hd1 : hexDigit? c1 with
    | none => simp [hd1] at h
    | some d1 =>
      cases hd2 : hexDigit? c2 with
      | none => simp [hd1, hd2] at h
      | some d2 =>
        simp only [hd1, hd2, bind, Option.bind] at h
        have hih := ih d1 d2 h
        simp only [Array.size_push] at hih
        simp only [List.length_cons]
        omega

theorem parseHex_size (s : String) (buf : ByteArray) (h : parseHex s = some buf) :
    2 * buf.size = s.toList.length := by
  have hsz := parseHexChars_size s.toList #[] buf h
  simpa using hsz

theorem parseHex_odd_length (s : String) (h : s.toList.length % 2 = 1) : parseHex s = none := by
  cases hs : parseHex s with
  | none => rfl
  | some buf =>
    have hsz := parseHex_size s buf hs
    omega

theorem parseHex_isSome_iff (s : String) :
    (parseHex s).isSome = true ↔
      s.toList.length % 2 = 0 ∧ ∀ c ∈ s.toList, (hexDigit? c).isSome = true := by
  constructor
  · intro h
    cases hp : parseHex s with
    | none => simp [hp] at h
    | some buf =>
      have hsz := parseHex_size s buf hp
      exact ⟨by omega, parseHexChars_only_digits s.toList #[] buf hp⟩
  · rintro ⟨heven, hdig⟩
    rcases parseHexChars_complete s.toList #[] heven hdig with ⟨buf, hbuf⟩
    unfold parseHex
    simp [hbuf]

private theorem parseDecChars_iff (cs : List Char) (acc n : Nat) :
    parseDecChars cs acc = some n ↔
      (∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') ∧
      cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc = n := by
  induction cs generalizing acc with
  | nil =>
    simp [parseDecChars, eq_comm]
  | cons c rest ih =>
    unfold parseDecChars
    by_cases hc : ('0' ≤ c && c ≤ '9') = true
    · simp only [hc, ↓reduceIte]
      have hc' : '0' ≤ c ∧ c ≤ '9' := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
      rw [ih (acc * 10 + (c.toNat - '0'.toNat))]
      constructor
      · rintro ⟨hall, hfold⟩
        refine ⟨?_, hfold⟩
        intro x hx
        cases hx with
        | head => exact hc'
        | tail _ hm => exact hall x hm
      · rintro ⟨hall, hfold⟩
        exact ⟨fun x hx => hall x (List.mem_cons_of_mem c hx), hfold⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ('0' ≤ c ∧ c ≤ '9') := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
      constructor
      · intro h; cases h
      · rintro ⟨hall, _⟩; exact False.elim (hnot (hall c List.mem_cons_self))

theorem parseDecNat?_some_iff (s : String) (n : Nat) :
    parseDecNat? s = some n ↔
      s.toList ≠ [] ∧ (∀ c ∈ s.toList, '0' ≤ c ∧ c ≤ '9') ∧
      s.toList.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0 = n := by
  unfold parseDecNat?
  cases hcs : s.toList with
  | nil => simp
  | cons c rest =>
    rw [parseDecChars_iff]
    constructor
    · rintro ⟨hall, hfold⟩; exact ⟨by simp, hall, hfold⟩
    · rintro ⟨_, hall, hfold⟩; exact ⟨hall, hfold⟩

theorem parseDecNat?_empty : parseDecNat? "" = none := by
  simp [parseDecNat?]

theorem parseDecNat?_rejects_non_digit (s : String) (c : Char)
    (hc : c ∈ s.toList) (hnot : ¬ ('0' ≤ c ∧ c ≤ '9')) :
    parseDecNat? s = none := by
  cases hp : parseDecNat? s with
  | none => rfl
  | some n =>
    rw [parseDecNat?_some_iff] at hp
    exact False.elim (hnot (hp.2.1 c hc))

theorem runDecodeLine_iff (offStr hexStr out : String) :
    runDecodeLine offStr hexStr = some out ↔
      ∃ off buf n endOff,
        parseDecNat? offStr = some off ∧
        parseHex hexStr = some buf ∧
        decodeName buf off = some (n, endOff) ∧
        out = s!"OK {endOff - off} {Name.toText n}" := by
  constructor
  · intro h
    have h' : Option.bind (parseDecNat? offStr) (fun off =>
        Option.bind (parseHex hexStr) (fun buf =>
          Option.bind (decodeName buf off) (fun x =>
            some s!"OK {x.2 - off} {Name.toText x.1}"))) = some out := h
    rw [Option.bind_eq_some_iff] at h'
    rcases h' with ⟨off, hoff, h1⟩
    rw [Option.bind_eq_some_iff] at h1
    rcases h1 with ⟨buf, hbuf, h2⟩
    rw [Option.bind_eq_some_iff] at h2
    rcases h2 with ⟨⟨n, endOff⟩, hdec, hout⟩
    injection hout with hout_eq
    exact ⟨off, buf, n, endOff, hoff, hbuf, hdec, hout_eq.symm⟩
  · rintro ⟨off, buf, n, endOff, hoff, hbuf, hdec, rfl⟩
    unfold runDecodeLine
    simp [hoff, hbuf, hdec]

theorem runDecodeLine_sound (offStr hexStr out : String)
    (h : runDecodeLine offStr hexStr = some out) :
    ∃ off buf n endOff,
      parseDecNat? offStr = some off ∧
      parseHex hexStr = some buf ∧
      decodeName buf off = some (n, endOff) ∧
      Decodes buf off n endOff ∧
      Valid n ∧
      off < endOff ∧
      endOff ≤ buf.size ∧
      Name.ofText? (Name.toText n) = some n ∧
      out = s!"OK {endOff - off} {Name.toText n}" := by
  rcases (runDecodeLine_iff offStr hexStr out).mp h with ⟨off, buf, n, endOff, hoff, hbuf, hdec, hout⟩
  have hvalid := decode_valid buf off n endOff hdec
  have hlt := decode_off_lt_end buf off n endOff hdec
  have hle := decode_end_le buf off n endOff hdec
  have hdecs := (decodeName_iff_Decodes buf off n endOff).mp hdec
  have hrt_txt := Name.ofText?_toText n hvalid
  exact ⟨off, buf, n, endOff, hoff, hbuf, hdec, hdecs, hvalid, hlt, hle, hrt_txt, hout⟩

theorem runDecodeLine_ne_err (offStr hexStr : String) :
    runDecodeLine offStr hexStr ≠ some "ERR" := by
  intro h
  rcases (runDecodeLine_iff offStr hexStr "ERR").mp h with ⟨off, _, n, endOff, _, _, _, heq⟩
  have hlist := congrArg String.toList heq
  simp only [toString, String.toList_append] at hlist
  have hOK : ("OK ").toList = ['O', 'K', ' '] := rfl
  have hERR : ("ERR").toList = ['E', 'R', 'R'] := rfl
  rw [hERR, hOK] at hlist
  cases hlist

theorem runEncode_iff (text hex : String) :
    runEncode text = some hex ↔
      ∃ n wire, Name.ofText? text = some n ∧ encodeName n = some wire ∧ hex = toHex wire := by
  unfold runEncode
  cases htxt : Name.ofText? text with
  | none => simp
  | some n =>
    cases henc : encodeName n with
    | none => simp [henc]
    | some wire =>
      simp [henc, eq_comm]

theorem runEncode_roundtrip (text hex : String) (h : runEncode text = some hex) :
    ∃ n wire buf,
      Name.ofText? text = some n ∧
      Valid n ∧
      encodeName n = some wire ∧
      parseHex hex = some buf ∧
      decodeName buf 0 = some (n, wire.length) := by
  rw [runEncode_iff] at h
  rcases h with ⟨n, wire, htxt, henc, rfl⟩
  have hvalid := Name.ofText?_valid text n htxt
  have hhex := parseHex_toHex wire
  have hrt := by simpa using roundtrip n wire henc [] []
  exact ⟨n, wire, ⟨wire.toArray⟩, htxt, hvalid, henc, hhex, hrt⟩

theorem runNamesHex_iff (hexStr : String) (lines : List String) :
    runNamesHex hexStr = some lines ↔
      ∃ buf entries,
        parseHex hexStr = some buf ∧
        parseMessage buf = some entries ∧
        lines = entries.map formatMessageEntry := by
  constructor
  · intro h
    have h' : Option.bind (parseHex hexStr) (fun buf =>
        Option.bind (parseMessage buf) (fun entries =>
          some (entries.map formatMessageEntry))) = some lines := h
    rw [Option.bind_eq_some_iff] at h'
    rcases h' with ⟨buf, hbuf, h1⟩
    rw [Option.bind_eq_some_iff] at h1
    rcases h1 with ⟨entries, hmsg, hlines⟩
    injection hlines with hlines_eq
    exact ⟨buf, entries, hbuf, hmsg, hlines_eq.symm⟩
  · rintro ⟨buf, entries, hbuf, hmsg, rfl⟩
    unfold runNamesHex
    simp [hbuf, hmsg]

theorem runNamesHex_sound (hexStr : String) (lines : List String)
    (h : runNamesHex hexStr = some lines) :
    ∃ buf entries,
      parseHex hexStr = some buf ∧
      parseMessage buf = some entries ∧
      ValidMessage buf entries ∧
      lines.length = entries.length ∧
      lines = entries.map formatMessageEntry ∧
      (∀ sec n rt rc, (sec, n, rt, rc) ∈ entries → Valid n ∧ rt < 65536 ∧ rc < 65536) := by
  rcases (runNamesHex_iff hexStr lines).mp h with ⟨buf, entries, hbuf, hmsg, rfl⟩
  have hvm := (parseMessage_iff_ValidMessage buf entries).mp hmsg
  have hv_names := parseMessage_valid_names buf entries hmsg
  have hrt := parseMessage_rtypes_rclasses_lt buf entries hmsg
  refine ⟨buf, entries, hbuf, hmsg, hvm, ?_, rfl, ?_⟩
  · simp
  · intro sec n rt rc hmem
    exact ⟨hv_names (sec, n, rt, rc) hmem, hrt (sec, n, rt, rc) hmem⟩

theorem processDecodeStdinLine_iff (line out : String) :
    processDecodeStdinLine line = out ↔
      (∃ offStr hexStr, line.splitOn " " = [offStr, hexStr] ∧ runDecodeLine offStr hexStr = some out) ∨
      (out = "ERR" ∧ ∀ offStr hexStr, line.splitOn " " = [offStr, hexStr] → runDecodeLine offStr hexStr = none) := by
  unfold processDecodeStdinLine
  cases hsp : line.splitOn " " with
  | nil =>
    constructor
    · intro h; exact Or.inr ⟨h.symm, fun _ _ heq => by cases heq⟩
    · rintro (⟨_, _, heq, _⟩ | ⟨rfl, _⟩)
      · cases heq
      · rfl
  | cons a rest =>
    cases rest with
    | nil =>
      constructor
      · intro h; exact Or.inr ⟨h.symm, fun _ _ heq => by cases heq⟩
      · rintro (⟨_, _, heq, _⟩ | ⟨rfl, _⟩)
        · cases heq
        · rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.cons.injEq, and_true]
        cases hrun : runDecodeLine a b with
        | none =>
          simp only [Option.getD_none]
          constructor
          · intro h; exact Or.inr ⟨h.symm, fun _ _ heq => by rcases heq with ⟨rfl, rfl⟩; exact hrun⟩
          · rintro (⟨_, _, ⟨rfl, rfl⟩, hnone⟩ | ⟨rfl, _⟩)
            · rw [hrun] at hnone; cases hnone
            · rfl
        | some res =>
          simp only [Option.getD_some]
          constructor
          · intro h; subst h; exact Or.inl ⟨a, b, ⟨rfl, rfl⟩, hrun⟩
          · rintro (⟨_, _, ⟨rfl, rfl⟩, hsome⟩ | ⟨rfl, hall⟩)
            · rw [hrun] at hsome; exact Option.some.inj hsome
            · have hnone := hall a b ⟨rfl, rfl⟩; rw [hrun] at hnone; cases hnone
      | cons c rest3 =>
        constructor
        · intro h; exact Or.inr ⟨h.symm, fun _ _ heq => by cases heq⟩
        · rintro (⟨_, _, heq, _⟩ | ⟨rfl, _⟩)
          · cases heq
          · rfl

theorem processDecodeStdinLine_ok_iff (line : String) :
    processDecodeStdinLine line ≠ "ERR" ↔
      ∃ offStr hexStr off buf n endOff,
        line.splitOn " " = [offStr, hexStr] ∧
        parseDecNat? offStr = some off ∧
        parseHex hexStr = some buf ∧
        decodeName buf off = some (n, endOff) ∧
        processDecodeStdinLine line = s!"OK {endOff - off} {Name.toText n}" := by
  constructor
  · intro hne
    rcases (processDecodeStdinLine_iff line (processDecodeStdinLine line)).mp rfl with
      ⟨offStr, hexStr, hsp, hrun⟩ | ⟨herr, _⟩
    · rcases (runDecodeLine_iff offStr hexStr _).mp hrun with ⟨off, buf, n, endOff, hoff, hbuf, hdec, hout⟩
      exact ⟨offStr, hexStr, off, buf, n, endOff, hsp, hoff, hbuf, hdec, hout⟩
    · exact False.elim (hne herr)
  · rintro ⟨offStr, hexStr, off, buf, n, endOff, hsp, hoff, hbuf, hdec, heq⟩
    have hrun : runDecodeLine offStr hexStr = some (processDecodeStdinLine line) := by
      rw [runDecodeLine_iff]
      exact ⟨off, buf, n, endOff, hoff, hbuf, hdec, heq⟩
    intro herr
    rw [herr] at hrun
    exact runDecodeLine_ne_err offStr hexStr hrun

theorem processDecodeStdinLine_sound (line : String) (h : processDecodeStdinLine line ≠ "ERR") :
    ∃ offStr hexStr off buf n endOff,
      line.splitOn " " = [offStr, hexStr] ∧
      Decodes buf off n endOff ∧
      Valid n ∧
      processDecodeStdinLine line = s!"OK {endOff - off} {Name.toText n}" := by
  rcases (processDecodeStdinLine_ok_iff line).mp h with
    ⟨offStr, hexStr, off, buf, n, endOff, hsp, _, _, hdec, heq⟩
  exact ⟨offStr, hexStr, off, buf, n, endOff, hsp,
    (decodeName_iff_Decodes buf off n endOff).mp hdec, decode_valid buf off n endOff hdec, heq⟩

private theorem formatMessageEntry_ne_err (entry : Section × DomainName × Nat × Nat) :
    formatMessageEntry entry ≠ "ERR" := by
  rcases entry with ⟨sec, name, rtype, rclass⟩
  intro h
  unfold formatMessageEntry at h
  have hlist := congrArg String.toList h
  simp only [toString, String.toList_append] at hlist
  have hERR : ("ERR").toList = ['E', 'R', 'R'] := rfl
  have hqd : ("qd").toList = ['q', 'd'] := rfl
  have han : ("an").toList = ['a', 'n'] := rfl
  have hns : ("ns").toList = ['n', 's'] := rfl
  have har : ("ar").toList = ['a', 'r'] := rfl
  rw [hERR] at hlist
  cases sec
  · change ("qd").toList ++ _ = _ at hlist; rw [hqd] at hlist; cases hlist
  · change ("an").toList ++ _ = _ at hlist; rw [han] at hlist; cases hlist
  · change ("ns").toList ++ _ = _ at hlist; rw [hns] at hlist; cases hlist
  · change ("ar").toList ++ _ = _ at hlist; rw [har] at hlist; cases hlist

theorem processNamesStdinLine_ok (line : String) (lines : List String)
    (h : runNamesHex line = some lines) :
    processNamesStdinLine line = lines ++ ["---"] := by
  unfold processNamesStdinLine
  simp [h]

theorem processNamesStdinLine_err (line : String)
    (h : runNamesHex line = none) :
    processNamesStdinLine line = ["ERR", "---"] := by
  unfold processNamesStdinLine
  simp [h]

theorem processNamesStdinLine_err_iff (line : String) :
    processNamesStdinLine line = ["ERR", "---"] ↔ runNamesHex line = none := by
  unfold processNamesStdinLine
  cases h : runNamesHex line with
  | none => simp
  | some lines =>
    constructor
    · intro heq
      cases lines with
      | nil => simp at heq
      | cons l rest =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        rcases (runNamesHex_iff line ("ERR" :: rest)).mp h with ⟨_, entries, _, _, hmap⟩
        cases entries with
        | nil => simp at hmap
        | cons e _ =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          exact False.elim (formatMessageEntry_ne_err e hmap.1.symm)
    · intro hnone
      cases hnone

theorem processNamesStdinLine_last (line : String) :
    (processNamesStdinLine line).getLast? = some "---" := by
  unfold processNamesStdinLine
  cases runNamesHex line with
  | none => rfl
  | some lines => simp

theorem processNamesStdinLine_nonempty (line : String) :
    processNamesStdinLine line ≠ [] := by
  unfold processNamesStdinLine
  cases runNamesHex line with
  | none => simp
  | some lines => simp

theorem stripLineEnding_id (line : String)
    (hn : line.endsWith "\n" = false) (hr : line.endsWith "\r" = false) :
    stripLineEnding line = line := by
  simp [stripLineEnding, hn, hr]

#print axioms hexDigit?_hexChar
#print axioms hexDigit?_hexCharUpper
#print axioms hexDigit?_some_iff
#print axioms parseHex_toHex
#print axioms parseHex_toHexUpper
#print axioms parseHex_isSome_iff
#print axioms parseHex_size
#print axioms parseHex_odd_length
#print axioms parseDecNat?_some_iff
#print axioms parseDecNat?_rejects_non_digit
#print axioms runDecodeLine_iff
#print axioms runDecodeLine_sound
#print axioms runEncode_iff
#print axioms runEncode_roundtrip
#print axioms runNamesHex_iff
#print axioms runNamesHex_sound
#print axioms processDecodeStdinLine_iff
#print axioms processDecodeStdinLine_ok_iff
#print axioms processDecodeStdinLine_sound
#print axioms processNamesStdinLine_ok
#print axioms processNamesStdinLine_err
#print axioms processNamesStdinLine_err_iff
#print axioms processNamesStdinLine_last
#print axioms processNamesStdinLine_nonempty
#print axioms stripLineEnding_id

end Cli
end DnsCompress
