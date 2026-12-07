/-
Pure CLI argument parsing, hex conversion, and output formatting for `dnscompress`.
Handles single-shot and `--stdin` line formatting without performing `IO`.
Does not perform formal proofs or process/stream I/O; covered by `Tests.lean` and Python tests.
-/

import DnsCompress.Name
import DnsCompress.Codec
import DnsCompress.Text
import DnsCompress.Message

namespace DnsCompress
namespace Cli

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexChars (cs : List Char) (acc : Array UInt8) : Option ByteArray :=
  match cs with
  | [] => some ⟨acc⟩
  | [_] => none
  | c1 :: c2 :: rest => do
    let d1 ← hexDigit? c1
    let d2 ← hexDigit? c2
    parseHexChars rest (acc.push (UInt8.ofNat (d1 * 16 + d2)))

def parseHex (s : String) : Option ByteArray :=
  parseHexChars s.toList #[]

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

def toHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

def parseDecChars (cs : List Char) (acc : Nat) : Option Nat :=
  match cs with
  | [] => some acc
  | c :: rest =>
    if '0' ≤ c && c ≤ '9' then
      parseDecChars rest (acc * 10 + (c.toNat - '0'.toNat))
    else none

-- Rejects empty strings, `+`/`-` signs, and `_` (which `String.toNat?` accepts).
def parseDecNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDecChars cs 0

def runDecodeLine (offStr hexStr : String) : Option String := do
  let off ← parseDecNat? offStr
  let buf ← parseHex hexStr
  let (name, endOff) ← decodeName buf off
  pure s!"OK {endOff - off} {Name.toText name}"

def runEncode (text : String) : Option String := do
  let name ← Name.ofText? text
  let wire ← encodeName name
  pure (toHex wire)

def formatMessageEntry (entry : Section × DomainName × Nat × Nat) : String :=
  let (sec, name, rtype, rclass) := entry
  s!"{sec.toString} {Name.toText name} {rtype} {rclass}"

def runNamesHex (hexStr : String) : Option (List String) := do
  let buf ← parseHex hexStr
  let entries ← parseMessage buf
  pure (entries.map formatMessageEntry)

-- Strip only one trailing `\n` or `\r\n` so leading/trailing spaces still fail validation.
def stripLineEnding (line : String) : String :=
  let s := if line.endsWith "\n" then (line.dropEnd 1).toString else line
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

def processDecodeStdinLine (line : String) : String :=
  match line.splitOn " " with
  | [offStr, hexStr] => (runDecodeLine offStr hexStr).getD "ERR"
  | _ => "ERR"

def processNamesStdinLine (line : String) : List String :=
  match runNamesHex line with
  | none => ["ERR", "---"]
  | some lines => lines ++ ["---"]

def usage : String :=
  String.intercalate "\n"
    [ "usage:"
    , "  dnscompress decode <offset> <hex>"
    , "  dnscompress decode --stdin"
    , "  dnscompress names <hex>"
    , "  dnscompress names --stdin"
    , "  dnscompress encode <text>"
    ]

end Cli
end DnsCompress
