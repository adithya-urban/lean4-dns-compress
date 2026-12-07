namespace DnsCompress

abbrev Label := List UInt8
abbrev DomainName := List Label

def LabelOk (l : Label) : Prop := 0 < l.length ∧ l.length ≤ 63

def sumLens (n : DomainName) : Nat := (n.map (fun l => 1 + l.length)).sum

def wireLen (n : DomainName) : Nat := 1 + sumLens n

def Valid (n : DomainName) : Prop := (∀ l ∈ n, LabelOk l) ∧ wireLen n ≤ 255

def isValidBool (n : DomainName) : Bool :=
  n.all (fun l => 0 < l.length && l.length ≤ 63) && wireLen n ≤ 255

end DnsCompress
