import Queen75.NineteenBoard

namespace Queen75.Nineteen
open Queen75.Imbalance

/-- Both signs of each coordinate of the twenty-element class are on
the translated board. The opposite sign to t yields the diameter bound. -/
theorem Board.diameter {qs : List Cell} {i j : Nat} {a : Int}
    (d : Board qs i j a) (z : Int) (hz : z ∈ Z qs i a)
    (t : Int) (ht : t ∈ T qs i a) : z.natAbs + t.natAbs ≤ 74 := by
  have h₁ := shifted_range hz
  have h₂ := shifted_range (d.grid.sz z hz)
  have h₃ := shifted_range ht
  omega

end Queen75.Nineteen
