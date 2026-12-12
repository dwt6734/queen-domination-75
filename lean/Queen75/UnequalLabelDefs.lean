import Queen75.UnequalCentred

/-!
# IV.3. Consequences of the two pairs of rectangle covers

In this file every coordinate and every diagonal label is in centred
units. One such unit corresponds to two steps on the original board.
-/
namespace Queen75.Unequal

def Many (P : Int → Prop) (d s : List Int) : Prop :=
  ∃ D S : List Int, D.Nodup ∧ S.Nodup ∧ D ⊆ d ∧ S ⊆ s ∧
    D.length + S.length ≥ 34 ∧ ∀ z ∈ D++S, P z

def Short (r u d s : List Int) : Prop :=
  (∃ t : Int, ∀ z : Int, -9 ≤ z → z ≤ 9 → z ≠ t → z ∈ r ∧ z ∈ u) ∧
    Many (fun z => -9 ≤ z ∧ z ≤ 9) d s

def strip (k : Int) : List Int :=
  let xs := [k+1,k+2,k+3,k+4,k+5,k+6,k+7,k+8,k+9,k+10]
  xs ++ xs.map Neg.neg

def orient (e : Int) (xs : List Int) := xs.map (fun z => e * z)

def dstrip (c : Int) : List Int :=
  [-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,2*c+9]
def sstrip : List Int := [-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8]

/-- The two projections are the symmetric ten-radius strip after
deleting opposite endpoints. The sign e implements the optional
reflection of both axes. The last implication supplies the two extra
sums when the missing endpoint difference is not present. -/
structure Pattern (r u d s : List Int) (e k c : Int) : Prop where
  sign : e = 1 ∨ e = -1
  range : 0 ≤ k ∧ k ≤ 9
  endpoint : c = k+1 ∨ c = -k-10
  x : (orient e r).Perm ((strip k).erase c)
  y : (orient e u).Perm ((strip k).erase (-c))
  dif : dstrip c ⊆ orient e d
  sum : sstrip ⊆ orient e s
  extra : 8 ∉ orient e d → [2*c+10,-(2*c+10)] ⊆ orient e s

end Queen75.Unequal
