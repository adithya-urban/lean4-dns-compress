import DnsCompress

open DnsCompress

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexChars (cs : List Char) (acc : Array UInt8) : Option ByteArray :=
  match cs with
  | [] => some ⟨acc⟩
  | [_] => none
  | c1 :: c2 :: rest => do
    let d1 ← hexDigit? c1
    let d2 ← hexDigit? c2
    parseHexChars rest (acc.push (UInt8.ofNat (d1 * 16 + d2)))

private def parseHex (s : String) : Option ByteArray :=
  parseHexChars s.toList #[]

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

private def toHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def runDecodeLine (offStr hexStr : String) : Option String := do
  let off ← offStr.toNat?
  let buf ← parseHex hexStr
  let (name, endOff) ← decodeName buf off
  pure s!"OK {endOff - off} {Name.toText name}"

private partial def decodeStdinLoop (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then pure ()
  else
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let parts := trimmed.splitOn " "
      match parts with
      | [offStr, hexStr] =>
        match runDecodeLine offStr hexStr with
        | some out => IO.println out
        | none => IO.println "ERR"
      | [offStr] =>
        match runDecodeLine offStr "" with
        | some out => IO.println out
        | none => IO.println "ERR"
      | _ => IO.println "ERR"
    decodeStdinLoop stdin

private partial def namesStdinLoop (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then pure ()
  else
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      match parseHex trimmed >>= parseMessage with
      | none =>
        IO.println "ERR"
        IO.println "---"
      | some entries =>
        for (sec, name, rtype, rclass) in entries do
          IO.println s!"{sec.toString} {Name.toText name} {rtype} {rclass}"
        IO.println "---"
    namesStdinLoop stdin

private def usage : String :=
  String.intercalate "\n"
    [ "usage:"
    , "  dnscompress decode <offset> <hex>"
    , "  dnscompress decode --stdin"
    , "  dnscompress names <hex>"
    , "  dnscompress names --stdin"
    , "  dnscompress encode <text>"
    ]

private def failErr : IO UInt32 := do
  IO.println "ERR"
  pure 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println usage
    pure 0
  | ["decode", "--stdin"] =>
    let stdin ← IO.getStdin
    decodeStdinLoop stdin
    pure 0
  | ["decode", offStr, hexStr] =>
    match runDecodeLine offStr hexStr with
    | some out =>
      IO.println out
      pure 0
    | none => failErr
  | ["names", "--stdin"] =>
    let stdin ← IO.getStdin
    namesStdinLoop stdin
    pure 0
  | ["names", hexStr] =>
    match parseHex hexStr >>= parseMessage with
    | some entries =>
      for (sec, name, rtype, rclass) in entries do
        IO.println s!"{sec.toString} {Name.toText name} {rtype} {rclass}"
      pure 0
    | none => failErr
  | ["encode", text] =>
    match Name.ofText? text >>= encodeName with
    | some wire =>
      IO.println (toHex wire)
      pure 0
    | none => failErr
  | _ => failErr
