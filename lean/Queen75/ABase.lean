import Queen75.EvenBoard
import Queen75.AppendixArithmetic

namespace Queen75.Even

/-- A list of core labels of one parity, with reference radius J. -/
structure Side (J : Int) (l : List Int) : Prop where
  len : (l.length:Int) = J+1
  mem : ∀ z ∈ l, -36 ≤ z ∧ z ≤ 36 ∧ z%2 = J%2

/-- A pair of omitted labels must lie on a row or column of the extra queen.
    The second parity is opposite J. -/
def Meet (J e f : Int) (l r : List Int) : Prop :=
  ∀ z w : Int, z%2 = J%2 → w%2 ≠ J%2 → z.natAbs + w.natAbs ≤ 37 →
    z ∉ l → w ∉ r → z-e = w-f ∨ z-e = -(w-f)

structure Reduced (L e f : Int) (x y t v : List Int) : Prop where
  lo : 0 ≤ L
  hi : L ≤ 36
  even : L%2 = 0
  ep : 0 < e
  eo : e%2 = 1
  fp : 0 ≤ f
  fe : f%2 = 0
  bd : e+f ≤ 37
  sx : Side L x
  sy : Side (35-L) y
  st : Side (35-L) t
  sv : Side L v
  sumx : x.sum + t.sum = 0
  sumy : y.sum + v.sum = 0
  en : sq x + sq y + sq t + sq v = 16872
  xy : Meet L e f x y
  tv : Meet (35-L) e f (e::t) (f::v)
end Queen75.Even
