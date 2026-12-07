/-
Presentation-text formatter and parser (`Name.toText`, `Name.ofText?`).
Handles dot-terminated ASCII names, backslash escapes, and `\DDD` escapes.
Does not support IDNA/non-ASCII text or relative names, and is tested rather than proved.
-/

import DnsCompress.Name

namespace DnsCompress
namespace Name

def isEscapedChar (b : UInt8) : Bool :=
  let c := b.toNat
  c == 0x22 || c == 0x24 || c == 0x28 || c == 0x29 ||
  c == 0x2E || c == 0x3B || c == 0x40 || c == 0x5C

def formatByte (b : UInt8) : String :=
  let c := b.toNat
  if isEscapedChar b then
    String.ofList ['\\', Char.ofNat c]
  else if c < 0x21 || c > 0x7E then
    let d1 := Char.ofNat (0x30 + c / 100)
    let d2 := Char.ofNat (0x30 + (c / 10) % 10)
    let d3 := Char.ofNat (0x30 + c % 10)
    String.ofList ['\\', d1, d2, d3]
  else
    String.singleton (Char.ofNat c)

def formatLabel (l : Label) : String :=
  String.join (l.map formatByte)

/-- Format a domain name in DNS presentation syntax matching dnspython `to_text()`. -/
def toText : DomainName → String
  | [] => "."
  | n => String.join (n.map (fun l => formatLabel l ++ "."))

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def digitVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

def parseChars (cs : List Char) (cur : List UInt8) (acc : List Label) :
    Option DomainName :=
  match cs with
  | [] =>
    if cur.isEmpty then some acc.reverse else none
  | '.' :: rest =>
    if cur.isEmpty then none
    else parseChars rest [] (cur.reverse :: acc)
  | '\\' :: d1 :: d2 :: d3 :: rest =>
    if isAsciiDigit d1 && isAsciiDigit d2 && isAsciiDigit d3 then
      let val := digitVal d1 * 100 + digitVal d2 * 10 + digitVal d3
      if val > 255 then none
      else parseChars rest (UInt8.ofNat val :: cur) acc
    else if d1.toNat < 128 && !isAsciiDigit d1 then
      parseChars (d2 :: d3 :: rest) (UInt8.ofNat d1.toNat :: cur) acc
    else none
  | '\\' :: c :: rest =>
    if c.toNat < 128 && !isAsciiDigit c then
      parseChars rest (UInt8.ofNat c.toNat :: cur) acc
    else none
  | ['\\'] => none
  | c :: rest =>
    if c.toNat < 128 then
      parseChars rest (UInt8.ofNat c.toNat :: cur) acc
    else none

/-- Parse an absolute dot-terminated ASCII domain name into a `DomainName`. -/
def ofText? (s : String) : Option DomainName :=
  if s == "." then some []
  -- Even if every byte of a valid 255-byte name uses a 4-char `\DDD` escape, text is at most 1004 bytes.
  else if s.isEmpty || s.utf8ByteSize > 1016 then none
  else do
    let n ← parseChars s.toList [] []
    if isValidBool n then some n else none

end Name
end DnsCompress
