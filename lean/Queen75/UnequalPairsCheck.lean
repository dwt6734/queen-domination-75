import Queen75.UnequalPairsData

namespace Queen75.Unequal

/-- After subtracting the smallest entry, the nine other entries belong here. -/
def offsets : List Int := [2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36]

def restore (us : List Int) := (0 :: us).map (fun z => z - us.sum / 10)
def atSquare (q : Int) := (buckets.lookup q).getD []

def testOffsets (us : List Int) : Bool :=
  us.sum % 10 != 0 || ZI.cube (restore us) != 0 ||
    (atSquare (Even.sq (restore us))).contains (restore us)

def walk : List Int → Nat → List Int → Bool
  | _, 0, acc => testOffsets acc
  | [], _+1, _ => true
  | z::zs, n+1, acc =>
    if zs.length < n then true else
    walk zs n (z::acc) && walk zs (n+1) acc

def piece (l : List Int) : Bool := walk (offsets.take 13).reverse (9-l.length) l

end Queen75.Unequal
