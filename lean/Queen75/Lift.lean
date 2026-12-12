import Queen75.BoardReflection
import Queen75.FullAccounting
import Queen75.AbstractGrid
namespace Queen75.Lift
open Queen75.Full Queen75.Imbalance

def U (qs : List Cell) (t : Int) := (cols qs).map (·-t)
def E (qs : List Cell) (t : Int) := mirror (U qs t)
def J (qs : List Cell) (t : Int) := (diff qs).map (·+t)
def K (qs : List Cell) (t : Int) := (plus qs).map (·-t)
def X (qs : List Cell) (t i : Int) := (E qs t).filter fun x => (x+t)%2 == i

structure Base (qs : List Cell) (t : Int) : Prop where
  ok : Legal 75 qs
  dom : Dominates 75 qs
  len : qs.length = 38
  bal : Balanced19 qs
  r0 : vr qs 0 = 19
  r1 : vr qs 1 = 19
  x20 : vc qs 0 = 20 ∨ vc qs 1 = 20
  upper : (E qs t).length ≤ 40
  qsum : (qX qs).sum = 38*t
  classMean : ∀ k : Nat, k ≤ 1 → (qX (Spacing.colour qs k)).sum = 19*t
  perm : (J qs t).Perm (K qs t)
  cov : ZI.Cover (E qs t) (rows qs) (J qs t) (J qs t)
  big : ∃ i : Int, 0 ≤ i ∧ i ≤ 1 ∧ (X qs t i).length = 20 ∧
    ∀ x ∈ X qs t i, x ∈ U qs t

end Queen75.Lift
