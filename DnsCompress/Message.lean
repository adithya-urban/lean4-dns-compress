import DnsCompress.Name
import DnsCompress.Codec

namespace DnsCompress

inductive Section where
  | qd
  | an
  | ns
  | ar
  deriving Repr, BEq

def Section.toString : Section → String
  | .qd => "qd"
  | .an => "an"
  | .ns => "ns"
  | .ar => "ar"

private def u16At (buf : ByteArray) (off : Nat) : Option Nat := do
  let hi ← byteAt buf off
  let lo ← byteAt buf (off + 1)
  pure (hi.toNat * 256 + lo.toNat)

private def walkQuestions (buf : ByteArray) (off : Nat) :
    Nat → Option (List (Section × DomainName × Nat × Nat) × Nat)
  | 0 => some ([], off)
  | k + 1 => do
    let (name, p) ← decodeName buf off
    let qtype ← u16At buf p
    let qclass ← u16At buf (p + 2)
    let (rest, endOff) ← walkQuestions buf (p + 4) k
    pure ((Section.qd, name, qtype, qclass) :: rest, endOff)

private def walkRRs (sec : Section) (buf : ByteArray) (off : Nat) :
    Nat → Option (List (Section × DomainName × Nat × Nat) × Nat)
  | 0 => some ([], off)
  | k + 1 => do
    let (name, p) ← decodeName buf off
    let rtype ← u16At buf p
    let rclass ← u16At buf (p + 2)
    let _ ← u16At buf (p + 4)
    let _ ← u16At buf (p + 6)
    let rdlen ← u16At buf (p + 8)
    let nextOff := p + 10 + rdlen
    if nextOff > buf.size then none
    else do
      let (rest, endOff) ← walkRRs sec buf nextOff k
      pure ((sec, name, rtype, rclass) :: rest, endOff)

/-- Parse a DNS message header and walk question and RR owner names without interpreting RDATA. -/
def parseMessage (buf : ByteArray) : Option (List (Section × DomainName × Nat × Nat)) := do
  if buf.size < 12 then none
  let qdCount ← u16At buf 4
  let anCount ← u16At buf 6
  let nsCount ← u16At buf 8
  let arCount ← u16At buf 10
  let (qds, p1) ← walkQuestions buf 12 qdCount
  let (ans, p2) ← walkRRs .an buf p1 anCount
  let (nss, p3) ← walkRRs .ns buf p2 nsCount
  let (ars, endOff) ← walkRRs .ar buf p3 arCount
  if endOff != buf.size then none
  else pure (qds ++ ans ++ nss ++ ars)

end DnsCompress
