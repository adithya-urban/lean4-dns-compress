/-
DNS message framing and owner-name walker (`parseMessage`) with pointer-target caching.
Walks the 12-byte header and all four sections (`qd`, `an`, `ns`, `ar`), requiring exact buffer end.
Does not decode names inside RDATA, validate RRTYPE RDATA syntax, or interpret EDNS0 OPT fields.
-/

import Std.Data.HashMap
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

abbrev PtrCache := Std.HashMap Nat (DomainName × Nat × Nat)

def unwindPtrCache
    (segs : List (Nat × List Label × Nat × Nat))
    (suf : DomainName) (sufLen : Nat) (cache : PtrCache) : PtrCache :=
  match segs with
  | [] => cache
  | (t, revLabs, segLen, segEnd) :: rest =>
    let suf' := revLabs.reverse ++ suf
    let sufLen' := segLen + sufLen
    unwindPtrCache rest suf' sufLen' (cache.insert t (suf', sufLen', segEnd))

def goCached (buf : ByteArray) (limit start p total : Nat)
    (fullAcc : List Label) (endOff : Option Nat)
    (curTarget? : Option Nat) (curAcc : List Label) (curLen : Nat)
    (segs : List (Nat × List Label × Nat × Nat)) (cache : PtrCache) :
    Option (DomainName × Nat × PtrCache) :=
  if p < limit then
    match _h : byteAt buf p with
    | none => none
    | some b =>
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
              -- Re-check `eTop ≤ limit'` and remaining 255-byte budget so cached entries never bypass overlap or length rules.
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
      else none
  else none
termination_by (start, buf.size - p)
decreasing_by
  · have hp : p < buf.size := by
      unfold byteAt at _h
      rw [getElem?_eq_some_iff] at _h
      exact _h.1
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by assumption)

/-- Decode a domain name at `off`, caching resolved pointer targets in `cache`. -/
def decodeNameCached (buf : ByteArray) (off : Nat) (cache : PtrCache) :
    Option (DomainName × Nat × PtrCache) :=
  goCached buf buf.size off off 0 [] none none [] 0 [] cache

def u16At (buf : ByteArray) (off : Nat) : Option Nat := do
  let hi ← byteAt buf off
  let lo ← byteAt buf (off + 1)
  pure (hi.toNat * 256 + lo.toNat)

def walkQuestionsAux (buf : ByteArray) (off : Nat) (cache : PtrCache)
    (acc : List (Section × DomainName × Nat × Nat)) :
    Nat → Option (List (Section × DomainName × Nat × Nat) × Nat × PtrCache)
  | 0 => some (acc.reverse, off, cache)
  | k + 1 => do
    let (name, p, cache') ← decodeNameCached buf off cache
    let qtype ← u16At buf p
    let qclass ← u16At buf (p + 2)
    walkQuestionsAux buf (p + 4) cache' ((Section.qd, name, qtype, qclass) :: acc) k

def walkRRsAux (sec : Section) (buf : ByteArray) (off : Nat) (cache : PtrCache)
    (acc : List (Section × DomainName × Nat × Nat)) :
    Nat → Option (List (Section × DomainName × Nat × Nat) × Nat × PtrCache)
  | 0 => some (acc.reverse, off, cache)
  | k + 1 => do
    let (name, p, cache') ← decodeNameCached buf off cache
    let rtype ← u16At buf p
    let rclass ← u16At buf (p + 2)
    -- Bytes p+4..p+7 hold the 32-bit TTL (bounded once p+8..p+9 are in range).
    let rdlen ← u16At buf (p + 8)
    let nextOff := p + 10 + rdlen
    if nextOff > buf.size then none
    else walkRRsAux sec buf nextOff cache' ((sec, name, rtype, rclass) :: acc) k

/-- Parse a DNS message header and walk question and RR owner names without interpreting RDATA. -/
def parseMessage (buf : ByteArray) : Option (List (Section × DomainName × Nat × Nat)) := do
  if buf.size < 12 then none
  let qdCount ← u16At buf 4
  let anCount ← u16At buf 6
  let nsCount ← u16At buf 8
  let arCount ← u16At buf 10
  let cache0 : PtrCache := Std.HashMap.emptyWithCapacity 64
  let (qds, p1, cache1) ← walkQuestionsAux buf 12 cache0 [] qdCount
  let (ans, p2, cache2) ← walkRRsAux .an buf p1 cache1 [] anCount
  let (nss, p3, cache3) ← walkRRsAux .ns buf p2 cache2 [] nsCount
  let (ars, endOff, _) ← walkRRsAux .ar buf p3 cache3 [] arCount
  if endOff != buf.size then none
  else pure (qds ++ (ans ++ (nss ++ ars)))

end DnsCompress
