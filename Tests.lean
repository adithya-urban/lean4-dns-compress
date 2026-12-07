/-
Unit and regression test suite for `DnsCompress` (`lake exe dnscompress-tests`).
Exercises wire decoding, pointer policies, encoding, presentation text, message walking,
and pure CLI functions. Does not invoke external oracles (`tests/diff_*.py` handles that).
-/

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
  let r1 ← check "decodes uncompressed F.ISI.ARPA. from RFC 1035 buffer" (match decodeName rfc 20 with
    | some (n, 32) => Name.toText n == "F.ISI.ARPA."
    | _ => false)
  let r2 ← check "decodes compressed FOO.F.ISI.ARPA. pointer from RFC 1035 buffer" (match decodeName rfc 40 with
    | some (n, 46) => Name.toText n == "FOO.F.ISI.ARPA."
    | _ => false)
  let r3 ← check "decodes single zero byte as root domain" (match decodeName ⟨#[0]⟩ 0 with
    | some (n, 1) => n == [] && Name.toText n == "."
    | _ => false)
  let r4 ← check "decodes bare compression pointer to earlier label" (match decodeName ⟨#[1, 0x61, 0, 0xC0, 0]⟩ 3 with
    | some (n, 5) => Name.toText n == "a."
    | _ => false)
  let r5 ← check "decodes chained two-hop compression pointer" (match decodeName rfc 64 with
    | some (n, 66) => Name.toText n == "FOO.F.ISI.ARPA."
    | _ => false)
  let r6 ← check "rejects self-referential pointer at offset 0" (decodeName ⟨#[0xC0, 0x00]⟩ 0 |>.isNone)
  let r7 ← check "rejects two-step cyclic compression pointer" (decodeName ⟨#[0xC0, 0x02, 0xC0, 0x00]⟩ 0 |>.isNone)
  let r8 ← check "rejects forward compression pointer" (decodeName ⟨#[0xC0, 0x02, 0x00]⟩ 0 |>.isNone)
  let r9 ← check "rejects truncated one-byte compression pointer" (decodeName ⟨#[0xC0]⟩ 0 |>.isNone)
  let r10 ← check "rejects label truncated mid-payload" (decodeName ⟨#[0x03, 0x61, 0x62]⟩ 0 |>.isNone)
  let r11 ← check "rejects reserved label header byte 0x40" (decodeName ⟨#[0x40, 0x00]⟩ 0 |>.isNone)
  let r12 ← check "rejects reserved label header byte 0x80" (decodeName ⟨#[0x80, 0x00]⟩ 0 |>.isNone)

  -- Over-255-byte expanded name: 4 labels of 63 bytes + root = 257 > 255
  let lab63 : List UInt8 := [63] ++ List.replicate 63 0x61
  let over255 := ⟨(lab63 ++ lab63 ++ lab63 ++ lab63 ++ [0]).toArray⟩
  let r13 ← check "rejects uncompressed name exceeding 255 wire bytes" (decodeName over255 0 |>.isNone)

  -- Expanded via pointer over 255 bytes: 3*64 + 62 + 1 = 255 at 0, then 1-byte label + ptr at 256 -> 257
  let lab61 : List UInt8 := [61] ++ List.replicate 61 0x62
  let base255 := lab63 ++ lab63 ++ lab63 ++ lab61 ++ [0]
  let expOver255 := ⟨(base255 ++ [1, 0x63, 0xC0, 0]).toArray⟩
  let r14 ← check "rejects pointer-expanded name exceeding 255 wire bytes" (decodeName expOver255 255 |>.isNone)

  -- toText / ofText? round trip and exact formatting with dots, backslashes, spaces, specials, and all 256 bytes
  let special : DomainName :=
    [ [0x61, 0x2E, 0x62]
    , [0x5C, 0x20, 0x80, 0xFF]
    , [0x22, 0x28, 0x29, 0x3B, 0x40, 0x24]
    ]
  let txt := Name.toText special
  let r15 ← check "round-trips special escapes and all 256 byte values through text"
    (txt == "a\\.b.\\\\\\032\\128\\255.\\\"\\(\\)\\;\\@\\$." &&
     Name.ofText? txt == some special &&
     (List.range 256).all (fun b =>
       let lab : Label := [UInt8.ofNat b]
       Name.ofText? (Name.toText [lab]) == some [lab]))

  let r15c ← check "rejects invalid label lengths and overlong names in encodeName"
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
  let r15d ← check "rejects pointer target label run overlapping caller offset"
    ((decodeName overlapBuf 17 |>.isNone) &&
     (decodeName ⟨#[1, 0x61, 0, 1, 0x62, 0xC0, 0]⟩ 3 == some ([[0x62], [0x61]], 7)))

  let r15b ← check "rejects relative names without trailing dot in ofText?"
    ((Name.ofText? "a" |>.isNone) &&
     (Name.ofText? "www.example.com" |>.isNone) &&
     (Name.ofText? "a\\." |>.isNone) &&
     (Name.ofText? "\\046" |>.isNone) &&
     Name.ofText? "." == some [] &&
     Name.ofText? "\\.." == some [[0x2E]])

  let r16 ← check "walks compressed owner names across qd, an, and ar sections" (match parseMessage testMessage with
    | some [ (.qd, qn, 1, 1), (.an, an, 1, 1), (.ar, arn, 28, 1) ] =>
      Name.toText qn == "www.example.com." &&
      Name.toText an == "www.example.com." &&
      Name.toText arn == "ns.www.example.com."
    | _ => false)

  let trailingMsg : ByteArray := ⟨testMessage.data ++ #[0xDE, 0xAD, 0xBE, 0xEF]⟩
  let r17 ← check "rejects message with trailing bytes after ar section" (parseMessage trailingMsg |>.isNone)

  let r18 ← check "rejects every strict prefix truncation of a valid message"
    ((List.range testMessage.size).all (fun i => (parseMessage (testMessage.extract 0 i)).isNone))

  let overCountBytes := testMessage.data.set! 7 2
  let r19 ← check "rejects message whose header count exceeds available records" (parseMessage ⟨overCountBytes⟩ |>.isNone)

  let rdlenPastBytes := testMessage.data.set! (testMessage.size - 17) 0x11
  let r20 ← check "rejects resource record whose rdlength exceeds buffer size" (parseMessage ⟨rdlenPastBytes⟩ |>.isNone)

  -- Large question count (13,000 empty-owner questions) tests tail-recursive walkQuestions
  let qdCount13k : Nat := 13000
  let qdHdr13k : List UInt8 := [0x12, 0x34, 0x01, 0x00, 0x32, 0xC8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  let qdEntry : Array UInt8 := #[0, 0, 1, 0, 1]
  let qdBody13k := (List.range qdCount13k).foldl (fun (acc : Array UInt8) _ => acc ++ qdEntry) qdHdr13k.toArray
  let r21 ← check "walks 13000-question message without stack overflow" (match parseMessage ⟨qdBody13k⟩ with
    | some entries => entries.length == qdCount13k
    | none => false)

  let emptyMsg : ByteArray := ⟨#[0x12, 0x34, 0x81, 0x80, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let r22 ← check "accepts 12-byte message with zero counts in all sections" (parseMessage emptyMsg == some [])

  let hdr3q1n1a : Array UInt8 := #[0xAA, 0xBB, 0x81, 0x80, 0, 3, 0, 1, 0, 1, 0, 1]
  -- Offset 12: q0 = www.example.com. (17 bytes, ends 29) + qtype/qclass (4 -> 33)
  let q0Bytes : Array UInt8 := #[3, 0x77, 0x77, 0x77, 7, 0x65, 0x78, 0x61, 0x6D, 0x70, 0x6C, 0x65, 3, 0x63, 0x6F, 0x6D, 0, 0, 1, 0, 1]
  -- Offset 33: q1 = sub.(ptr->12) (5 -> 38 + 4 = 42); q2 = mail.(ptr->16) (6 -> 48 + 4 = 52)
  let q1Bytes : Array UInt8 := #[3, 0x73, 0x75, 0x62, 0xC0, 12, 0, 28, 0, 1]
  let q2Bytes : Array UInt8 := #[4, 0x6D, 0x61, 0x69, 0x6C, 0xC0, 16, 0, 15, 0, 1]
  -- Offset 54: AN owner=(ptr->33), type=16, cls=1, ttl=0, rdlen=2, RDATA=#[0xC0, 0x00]
  let anZeroRdPtr : Array UInt8 := #[0xC0, 33, 0, 16, 0, 1, 0, 0, 0, 0, 0, 2, 0xC0, 0x00]
  -- NS owner=(ptr->43), zero-length RDATA (rdlen=0)
  let nsZeroRdlen : Array UInt8 := #[0xC0, 43, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0]
  -- AR owner=edge.(ptr->54)
  let arPtrAn : Array UInt8 := #[4, 0x65, 0x64, 0x67, 0x65, 0xC0, 54, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4]
  let fullMsgBytes := hdr3q1n1a ++ q0Bytes ++ q1Bytes ++ q2Bytes ++ anZeroRdPtr ++ nsZeroRdlen ++ arPtrAn
  let r23 ← check "walks all four sections with cross-section pointers and 0xC000 rdata" (match parseMessage ⟨fullMsgBytes⟩ with
    | some [ (.qd, q0, 1, 1), (.qd, q1, 28, 1), (.qd, q2, 15, 1), (.an, an, 16, 1), (.ns, ns, 2, 1), (.ar, ar, 1, 1) ] =>
      Name.toText q0 == "www.example.com." &&
      Name.toText q1 == "sub.www.example.com." &&
      Name.toText q2 == "mail.example.com." &&
      Name.toText an == "sub.www.example.com." &&
      Name.toText ns == "mail.example.com." &&
      Name.toText ar == "edge.sub.www.example.com."
    | _ => false)

  let badAnOwnerBytes := hdr3q1n1a ++ q0Bytes ++ q1Bytes ++ q2Bytes ++
    #[0x40, 0x00, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] ++ nsZeroRdlen ++ arPtrAn
  let badNsOvercount := #[0x12, 0x34, 0x00, 0x00, 0, 0, 0, 0, 0, 1, 0, 0]
  let r24 ← check "rejects invalid rr owner name and ns section overcount"
    ((parseMessage ⟨badAnOwnerBytes⟩ |>.isNone) &&
     (parseMessage ⟨badNsOvercount⟩ |>.isNone))

  -- 127 1-byte labels + root byte: wireLen = 127 * 2 + 1 = 255
  let max127 : DomainName := List.replicate 127 [0x61]
  let maxText127 := String.intercalate "." (List.replicate 127 "a") ++ "."
  let maxMsgBytes :=
    match encodeName max127 with
    | some w =>
      #[0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] ++ w.toArray ++ #[0, 1, 0, 1] ++
        #[0xC0, 12, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0]
    | none => #[]
  let r25 ← check "round-trips and walks 127-label 255-byte domain name"
    (Name.ofText? maxText127 == some max127 &&
     Name.toText max127 == maxText127 &&
     match parseMessage ⟨maxMsgBytes⟩ with
     | some [ (.qd, q, 1, 1), (.an, a, 1, 1) ] => q == max127 && a == max127
     | _ => false)

  -- 18-hop pointer chain for decodeName
  let chainBody : Array UInt8 :=
    #[0x01, 0x7A, 0x00] ++
    ((List.range 18).foldl (fun (acc : Array UInt8) i =>
      let prevTarget := if i == 0 then 12 else 15 + (i - 1) * 2
      acc ++ #[UInt8.ofNat (0xC0 + prevTarget / 256), UInt8.ofNat (prevTarget % 256)]) #[])
  let lastHopOff := 15 + 17 * 2
  let chainHdr : Array UInt8 := #[0x00, 0x01, 0x00, 0x00, 0, 1, 0, 0, 0, 0, 0, 0]
  -- Message with 1 question and 19 answer RRs forming a 19-hop owner-name pointer chain
  let chainQ1 : Array UInt8 := #[0x01, 0x7A, 0x00, 0, 1, 0, 1] -- ends at 12 + 7 = 19
  let chainBodyMsg :=
    ((chainHdr.set! 5 1).set! 7 19) ++
    chainQ1 ++
    ((List.range 19).foldl (fun (acc : Array UInt8) i =>
      let ownerOff := if i == 0 then 12 else 19 + (i - 1) * 12
      acc ++ #[UInt8.ofNat (0xC0 + ownerOff / 256), UInt8.ofNat (ownerOff % 256),
               0, 1, 0, 1, 0, 0, 0, 1, 0, 0]) #[])
  let r26 ← check "decodes 18-hop decodeName and 19-hop parseMessage pointer chains"
    ((match decodeName ⟨chainHdr ++ chainBody⟩ lastHopOff with
      | some (n, endOff) => n == [[0x7A]] && endOff == lastHopOff + 2
      | none => false) &&
     (match parseMessage ⟨chainBodyMsg⟩ with
      | some entries => entries.length == 20 && entries.all (fun (_, n, _, _) => n == [[0x7A]])
      | none => false))

  let r27 ← check "rejects non-ascii UTF-8 and oversized inputs in ofText?"
    ((Name.ofText? "café." |>.isNone) &&
     (Name.ofText? "bücher.example." |>.isNone) &&
     (Name.ofText? (String.ofList (List.replicate 600 'a') ++ ".") |>.isNone) &&
     (Name.ofText? (String.intercalate "." (List.replicate 300 "a") ++ ".") |>.isNone))

  let r28 ← check "parses valid and rejects malformed decimal and hex CLI inputs"
    (Cli.parseDecNat? "0" == some 0 &&
     Cli.parseDecNat? "42" == some 42 &&
     (Cli.parseDecNat? "1_0" |>.isNone) &&
     (Cli.parseDecNat? "" |>.isNone) &&
     (Cli.parseDecNat? "-1" |>.isNone) &&
     (Cli.parseDecNat? "+0" |>.isNone) &&
     Cli.parseHex "ABCD" == some ⟨#[0xAB, 0xCD]⟩ &&
     (Cli.parseHex "0" |>.isNone) &&
     (Cli.parseHex "0g" |>.isNone) &&
     Cli.toHex [0x0A, 0xFF] == "0aff")

  let r29 ← check "formats single-shot and stdin CLI commands accurately"
    (Cli.runEncode "www.example.com." == some "03777777076578616d706c6503636f6d00" &&
     (Cli.runEncode "www.example.com" |>.isNone) &&
     Cli.runDecodeLine "0" "03777777076578616d706c6503636f6d00" == some "OK 17 www.example.com." &&
     Cli.runDecodeLine "3" "016100026263c000" == some "OK 5 bc.a." &&
     (Cli.runDecodeLine "1_0" "00" |>.isNone) &&
     Cli.stripLineEnding "0 00\n" == "0 00" &&
     Cli.stripLineEnding "0 00\r\n" == "0 00" &&
     Cli.stripLineEnding " 0 00 \r\n" == " 0 00 " &&
     Cli.stripLineEnding "\r\n" == "" &&
     Cli.processDecodeStdinLine "0 00" == "OK 1 ." &&
     Cli.processDecodeStdinLine " 0 00 " == "ERR" &&
     Cli.processDecodeStdinLine "" == "ERR" &&
     Cli.processDecodeStdinLine "0 00 extra" == "ERR" &&
     Cli.processNamesStdinLine (Cli.toHex emptyMsg.toList) == ["---"] &&
     Cli.processNamesStdinLine (" " ++ Cli.toHex emptyMsg.toList) == ["ERR", "---"] &&
     Cli.processNamesStdinLine "" == ["ERR", "---"] &&
     Cli.processNamesStdinLine "badhex" == ["ERR", "---"])

  -- Tail-recursive stack safety of readBytes and encodeLabels on large direct calls
  let bigBytes := ByteArray.mk (Array.replicate 20000 (0x41 : UInt8))
  let bigLabels : DomainName := List.replicate 20000 [0x41]
  let r30 ← check "runs readBytes and encodeLabels on 20000-item inputs without stack overflow"
    ((match readBytes bigBytes 0 20000 with
      | some bs => bs.length == 20000
      | none => false) &&
     (match encodeLabels bigLabels with
      | some bs => bs.length == 40000
      | none => false))

  let all := [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r15b, r15c, r15d,
              r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30]
  if all.all id then pure 0 else pure 1
