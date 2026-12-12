import Queen75.ZGrid
import Queen75.AxisDiff

/-!
# Comparing two grids with the same y-axis and the same labels

Scale each interpolation value by the other x-axis weight. If the signed
elementary coefficients agree below order r, the scaled difference has
the same leading-term rule as a grid with r more x-nodes.
-/

namespace Queen75.ZI
open Queen75.Unpaired

private def grid_delta (xs zs ys ds ss : List Int) (i j : Nat) : Int :=
  wt zs * test xs ys ds ss i j - wt xs * test zs ys ds ss i j

private theorem delta_rec {xs zs ys : List Int} {r : Nat}
    (hl : xs.length = zs.length) (px : 0 < xs.length)
    (hr : 0 < r) (low : ∀ m, m < r → E xs m = E zs m) :
    TestRec (grid_delta xs zs ys) (xs.length+r) ys.length
      (wt xs * wt zs * wt ys * (E zs r - E xs r)) := by
  constructor
  · intro i j h
    unfold grid_delta
    rw [test_nil, test_nil, ← Int.mul_assoc (wt zs), ← Int.mul_assoc (wt xs),
      ← Int.sub_mul]
    by_cases lt : j+1 < ys.length
    · rw [ev_low lt, Int.mul_zero, if_neg (by omega)]
    rw [eval_diff hl px hr low (by omega)]
    by_cases eq : i+1 = xs.length+r
    · have e : j+1 = ys.length := by omega
      rw [if_pos eq, if_pos ⟨eq,e⟩, ev_top e]
      ac_rfl
    rw [if_neg eq, if_neg (by omega), Int.zero_mul]
  · intro d ds ss i j
    simp only [grid_delta, test_d, Int.mul_sub, Int.mul_left_comm (wt zs) d,
      Int.mul_left_comm (wt xs) d]
    omega
  · intro s ds ss i j
    simp only [grid_delta, test_s, Int.mul_sub, Int.mul_add, Int.mul_left_comm (wt zs) s,
      Int.mul_left_comm (wt xs) s]
    omega

/-- The first potentially unequal coefficient of the two column polynomials
enters at degree r above the usual interpolation threshold. -/
theorem grid_diff {xs zs ys ds ss : List Int} {r i j : Nat}
    (hl : xs.length = zs.length) (px : 0 < xs.length) (py : 0 < ys.length)
    (hr : 0 < r) (low : ∀ m, m < r → E xs m = E zs m)
    (deg : ds.length + ss.length + i + j + 2 = xs.length + ys.length + r) :
    wt zs * test xs ys ds ss i j - wt xs * test zs ys ds ss i j =
      wt xs * wt zs * wt ys * (E zs r - E xs r) *
        coeff ds.length ss.length ((xs.length:Int)-1-i+r) := by
  by_cases z : ys.length = 0
  · exact False.elim (Nat.ne_of_gt py z)
  exact (delta_rec (ys := ys) hl px hr low).top ds ss i j
    ((xs.length:Int)-1-i+r) (by omega) (by omega)

end Queen75.ZI
