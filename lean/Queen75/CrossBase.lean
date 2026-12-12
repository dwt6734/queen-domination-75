import Queen75.Even

/-! Mixed orthodox boards, I.4. The four lists are the two directions
and the two residues modulo four. Here d = x-y and s = x+y. -/
open Queen75.Even
namespace Queen75.Cross

def z (i : Nat) : Int := if i%2 = 0 then 2*(i:Int)+1 else -(2*(i:Int)+1)

def Bounded (l : List Int) : Prop := ∀ u ∈ l, -73 ≤ u ∧ u ≤ 73

def repeatedImpossible : Prop :=
  ∀ (dp sp dm sm : List Int) (r : Int),
    dp.length + dm.length = 38 → dp.length = sm.length → dm.length = sp.length →
    Bounded dp → Bounded sp → Bounded dm → Bounded sm →
    -36 ≤ r → r ≤ 36 →
    dp.sum + dm.sum = r → sp.sum + sm.sum = r →
    sq dp + sq dm + (sq sp + sq sm) = 70300 + 2*(r*r) →
    (∀ i j : Nat, i+j ≤ 36 → z i ∈ dp ∨ z j ∈ sp) →
    (∀ i j : Nat, i+j ≤ 36 → -z i ∈ dm ∨ -z j ∈ sm) →
    False

def exceptionalImpossible : Prop :=
  ∀ (dp sp dm sm : List Int) (r t : Int),
    dp.length + dm.length = 37 → dp.length = sm.length → dm.length = sp.length →
    Bounded dp → Bounded sp → Bounded dm → Bounded sm →
    -37 ≤ r → r ≤ 37 → -37 ≤ t → t ≤ 37 →
    dp.sum + dm.sum = t → sp.sum + sm.sum = -t →
    sq dp + sq dm + (sq sp + sq sm) = 70300 - 2*(t*t) →
    (∀ i j : Nat, i+j ≤ 36 → z i ∈ dp ∨ z j ∈ sp ∨ z i + z j = 2*r) →
    (∀ i j : Nat, i+j ≤ 36 → -z i ∈ dm ∨ -z j ∈ sm ∨ -z i + -z j = 2*r) →
    False

end Queen75.Cross
