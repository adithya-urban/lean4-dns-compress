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
  have hvalid := decode_valid buf off n endOff hdec
  have hlt := decode_off_lt_end buf off n endOff hdec
  have hle := decode_end_le buf off n endOff hdec
  have hdecs := (decodeName_iff_Decodes buf off n endOff).mp hdec
  have hrt_txt := Name.ofText?_toText n hvalid
  exact ⟨off, buf, n, endOff, hoff, hbuf, hdec, hdecs, hvalid, hlt, hle, hrt_txt, hout_eq.symm⟩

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

theorem runNamesHex_sound (hexStr : String) (lines : List String)
    (h : runNamesHex hexStr = some lines) :
    ∃ buf entries,
      parseHex hexStr = some buf ∧
      parseMessage buf = some entries ∧
      ValidMessage buf entries ∧
      lines.length = entries.length ∧
      lines = entries.map formatMessageEntry ∧
      (∀ sec n rt rc, (sec, n, rt, rc) ∈ entries → Valid n ∧ rt < 65536 ∧ rc < 65536) := by
  have h' : Option.bind (parseHex hexStr) (fun buf =>
      Option.bind (parseMessage buf) (fun entries =>
        some (entries.map formatMessageEntry))) = some lines := h
  rw [Option.bind_eq_some_iff] at h'
  rcases h' with ⟨buf, hbuf, h1⟩
  rw [Option.bind_eq_some_iff] at h1
  rcases h1 with ⟨entries, hmsg, hlines⟩
  injection hlines with hlines_eq
  have hvm := (parseMessage_iff_ValidMessage buf entries).mp hmsg
  have hv_names := parseMessage_valid_names buf entries hmsg
  have hrt := parseMessage_rtypes_rclasses_lt buf entries hmsg
  refine ⟨buf, entries, hbuf, hmsg, hvm, ?_, hlines_eq.symm, ?_⟩
  · subst hlines_eq; simp
  · intro sec n rt rc hmem
    exact ⟨hv_names (sec, n, rt, rc) hmem, hrt (sec, n, rt, rc) hmem⟩

theorem processNamesStdinLine_nonempty (line : String) :
    processNamesStdinLine line ≠ [] := by
  unfold processNamesStdinLine
  cases runNamesHex line with
  | none => simp
  | some lines => simp

#print axioms hexDigit?_hexChar
#print axioms parseHex_toHex
#print axioms parseHex_size
#print axioms parseHex_odd_length
#print axioms parseDecNat?_some_iff
#print axioms parseDecNat?_rejects_non_digit
#print axioms runDecodeLine_sound
#print axioms runEncode_iff
#print axioms runEncode_roundtrip
#print axioms runNamesHex_sound
#print axioms processNamesStdinLine_nonempty

end Cli
end DnsCompress
