import DnsCompress

open DnsCompress

private def strBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

private def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS {name}"
    pure true
  else
    IO.println s!"FAIL {name}"
    pure false

private def setSlice (buf : Array UInt8) (off : Nat) (bs : List UInt8) : Array UInt8 :=
  bs.foldl (fun (st : Array UInt8 × Nat) b =>
    let (arr, i) := st
    if h : i < arr.size then (arr.set i b h, i + 1)
    else (arr, i + 1)) (buf, off) |>.1

private def rfc1035Buffer : ByteArray :=
  let base := Array.replicate 80 (0 : UInt8)
  -- Offset 20: F.ISI.ARPA
  let fIsiArpa : List UInt8 :=
    [1] ++ strBytes "F" ++ [3] ++ strBytes "ISI" ++ [4] ++ strBytes "ARPA" ++ [0]
  -- Offset 40: FOO.<ptr 20>
  let fooPtr : List UInt8 := [3] ++ strBytes "FOO" ++ [0xC0, 20]
  -- Offset 64: <ptr 40> (only a pointer, pointing to a name that contains a pointer)
  let onlyPtr : List UInt8 := [0xC0, 40]
  let b1 := setSlice base 20 fIsiArpa
  let b2 := setSlice b1 40 fooPtr
  let b3 := setSlice b2 64 onlyPtr
  ⟨b3⟩

private def testMessage : ByteArray :=
  -- Header: id=0x1234, flags=0x8180, qd=1, an=1, ns=0, ar=1
  let hdr : List UInt8 :=
    [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01]
  -- Offset 12: QD www.example.com. type A(1) class IN(1)
  let qdName := (encodeName [strBytes "www", strBytes "example", strBytes "com"]).getD []
  let qdMeta : List UInt8 := [0x00, 0x01, 0x00, 0x01]
  -- AN: ptr to 12 (0xC0 0x0C), type A(1), class IN(1), ttl=60, rdlen=4, rdata=1.2.3.4
  let anRR : List UInt8 :=
    [0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04, 1, 2, 3, 4]
  -- AR: ns.<ptr 12>, type AAAA(28), class IN(1), ttl=60, rdlen=16, rdata=16 zeros
  let arRR : List UInt8 :=
    [0x02] ++ strBytes "ns" ++ [0xC0, 0x0C, 0x00, 0x1C, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C,
     0x00, 0x10] ++ List.replicate 16 0
  ⟨(hdr ++ qdName ++ qdMeta ++ anRR ++ arRR).toArray⟩

def main : IO UInt32 := do
  let rfc := rfc1035Buffer
  let r1 ← check "rfc1035_f_isi_arpa" (match decodeName rfc 20 with
    | some (n, 32) => Name.toText n == "F.ISI.ARPA."
    | _ => false)
  let r2 ← check "rfc1035_foo_f_isi_arpa" (match decodeName rfc 40 with
    | some (n, 46) => Name.toText n == "FOO.F.ISI.ARPA."
    | _ => false)
  let r3 ← check "root_name" (match decodeName ⟨#[0]⟩ 0 with
    | some (n, 1) => n == [] && Name.toText n == "."
    | _ => false)
  let r4 ← check "only_pointer" (match decodeName ⟨#[1, 0x61, 0, 0xC0, 0]⟩ 3 with
    | some (n, 5) => Name.toText n == "a."
    | _ => false)
  let r5 ← check "chained_pointer" (match decodeName rfc 64 with
    | some (n, 66) => Name.toText n == "FOO.F.ISI.ARPA."
    | _ => false)
  let r6 ← check "self_pointer" (decodeName ⟨#[0xC0, 0x00]⟩ 0 |>.isNone)
  let r7 ← check "two_step_cycle" (decodeName ⟨#[0xC0, 0x02, 0xC0, 0x00]⟩ 0 |>.isNone)
  let r8 ← check "forward_pointer" (decodeName ⟨#[0xC0, 0x02, 0x00]⟩ 0 |>.isNone)
  let r9 ← check "missing_pointer_second_byte" (decodeName ⟨#[0xC0]⟩ 0 |>.isNone)
  let r10 ← check "truncated_label" (decodeName ⟨#[0x03, 0x61, 0x62]⟩ 0 |>.isNone)
  let r11 ← check "reserved_label_0x40" (decodeName ⟨#[0x40, 0x00]⟩ 0 |>.isNone)
  let r12 ← check "reserved_label_0x80" (decodeName ⟨#[0x80, 0x00]⟩ 0 |>.isNone)

  -- Over-255-byte expanded name: 4 labels of 63 bytes + root = 257 > 255
  let lab63 : List UInt8 := [63] ++ List.replicate 63 0x61
  let over255 := ⟨(lab63 ++ lab63 ++ lab63 ++ lab63 ++ [0]).toArray⟩
  let r13 ← check "over_255_wire_len" (decodeName over255 0 |>.isNone)

  -- Expanded via pointer over 255 bytes: 3*64 + 62 + 1 = 255 at 0, then 1-byte label + ptr at 256 -> 257
  let lab61 : List UInt8 := [61] ++ List.replicate 61 0x62
  let base255 := lab63 ++ lab63 ++ lab63 ++ lab61 ++ [0]
  let expOver255 := ⟨(base255 ++ [1, 0x63, 0xC0, 0]).toArray⟩
  let r14 ← check "over_255_pointer_expanded" (decodeName expOver255 255 |>.isNone)

  -- toText / ofText? round trip and exact formatting with dots, backslashes, spaces, specials, and all 256 bytes
  let special : DomainName :=
    [ [0x61, 0x2E, 0x62]
    , [0x5C, 0x20, 0x80, 0xFF]
    , [0x22, 0x28, 0x29, 0x3B, 0x40, 0x24]
    ]
  let txt := Name.toText special
  let r15 ← check "text_roundtrip_special"
    (txt == "a\\.b.\\\\\\032\\128\\255.\\\"\\(\\)\\;\\@\\$." &&
     Name.ofText? txt == some special &&
     (List.range 256).all (fun b =>
       let lab : Label := [UInt8.ofNat b]
       Name.ofText? (Name.toText [lab]) == some [lab]))

  let r15c ← check "encode_validation"
    ((encodeLabel [] |>.isNone) &&
     (encodeLabel (List.replicate 64 0x61) |>.isNone) &&
     (encodeLabel (List.replicate 63 0x61) |>.isSome) &&
     (encodeName [[], [0x61]] |>.isNone) &&
     (encodeName [List.replicate 64 0x61] |>.isNone) &&
     (encodeName [List.replicate 63 0x61, List.replicate 63 0x61,
                  List.replicate 63 0x61, List.replicate 63 0x61] |>.isNone) &&
     (encodeName [List.replicate 63 0x61, List.replicate 63 0x61,
                  List.replicate 63 0x61, List.replicate 61 0x61] |>.isSome))

  -- Pointer target label run overlapping caller's start offset must be rejected
  let overlapBuf : ByteArray :=
    ⟨#[0x0F] ++ (List.replicate 15 0x41).toArray ++ #[0x05, 0x03, 0x61, 0x62, 0x63, 0xC0, 0x00]⟩
  let r15d ← check "pointer_target_overlap"
    ((decodeName overlapBuf 17 |>.isNone) &&
     (decodeName ⟨#[1, 0x61, 0, 1, 0x62, 0xC0, 0]⟩ 3 == some ([[0x62], [0x61]], 7)))

  let r15b ← check "text_rejects_relative"
    ((Name.ofText? "a" |>.isNone) &&
     (Name.ofText? "www.example.com" |>.isNone) &&
     (Name.ofText? "a\\." |>.isNone) &&
     (Name.ofText? "\\046" |>.isNone) &&
     Name.ofText? "." == some [] &&
     Name.ofText? "\\.." == some [[0x2E]])

  let r16 ← check "message_walker_compressed" (match parseMessage testMessage with
    | some [ (.qd, qn, 1, 1), (.an, an, 1, 1), (.ar, arn, 28, 1) ] =>
      Name.toText qn == "www.example.com." &&
      Name.toText an == "www.example.com." &&
      Name.toText arn == "ns.www.example.com."
    | _ => false)

  let trailingMsg : ByteArray := ⟨testMessage.data ++ #[0xDE, 0xAD, 0xBE, 0xEF]⟩
  let r17 ← check "message_trailing_bytes" (parseMessage trailingMsg |>.isNone)

  let r18 ← check "message_truncated_all_boundaries"
    ((List.range testMessage.size).all (fun i => (parseMessage (testMessage.extract 0 i)).isNone))

  let overCountBytes := testMessage.data.set! 7 2
  let r19 ← check "message_overcount_header" (parseMessage ⟨overCountBytes⟩ |>.isNone)

  let rdlenPastBytes := testMessage.data.set! (testMessage.size - 17) 0x11
  let r20 ← check "message_rdlength_past_end" (parseMessage ⟨rdlenPastBytes⟩ |>.isNone)

  -- Large question count (13,000 empty-owner questions) tests tail-recursive walkQuestions
  let qdCount13k : Nat := 13000
  let qdHdr13k : List UInt8 := [0x12, 0x34, 0x01, 0x00, 0x32, 0xC8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  let qdEntry : Array UInt8 := #[0, 0, 1, 0, 1]
  let qdBody13k := (List.range qdCount13k).foldl (fun (acc : Array UInt8) _ => acc ++ qdEntry) qdHdr13k.toArray
  let r21 ← check "message_13k_questions" (match parseMessage ⟨qdBody13k⟩ with
    | some entries => entries.length == qdCount13k
    | none => false)

  let all := [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r15b, r15c, r15d, r16, r17, r18, r19, r20, r21]
  if all.all id then pure 0 else pure 1
