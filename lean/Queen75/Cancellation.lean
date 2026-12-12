import Queen75.Binom

/-!
Convert the first and mixed coefficient identities into moment identities.
The bounds on the even exponent put the relevant binomial coefficients
inside their supports, so all cancellation takes place in the integers.
-/
namespace Queen75.Interp

/-- Cancel the first coefficient using the derivative relation. -/
theorem cancel_mean (n : Nat) (a X u : Int) (hn : 1 ≤ n) (lo : 2 ≤ a)
    (hi : a ≤ 2*(n:Int)) (par : a%2 = 0)
    (h : X * K n a - 2 * (u * K (n-1) (a-2)) = 0) :
    (n:Int) * X = a * u := by
  by_cases z : n = 0
  · exact False.elim (Nat.ne_of_gt hn z)
  apply Int.eq_of_mul_eq_mul_right (K_ne n a (by omega) hi par)
  calc
    _ = (n:Int) * (X * K n a) := Int.mul_assoc _ _ _
    _ = (n:Int) * (2 * (u * K (n-1) (a-2))) := by rw [Int.sub_eq_zero.mp h]
    _ = u * (2 * (n:Int) * K (n-1) (a-2)) := by ac_rfl
    _ = u * (a * K n a) := by rw [K_ratio n a (by omega)]
    _ = _ := by ac_rfl

/-- Subtract Y times the first identity from the mixed one.
The remaining equation has exactly the first-moment form at order n-1. -/
theorem cancel_cov (n : Nat) (a X Y u v w : Int) (hn : 2 ≤ n) (lo : 2 ≤ a)
    (hi : a ≤ 2*(n:Int)-2) (par : a%2 = 0)
    (h : X * K n a - 2 * (u * K (n-1) (a-2)) = 0)
    (g : X * Y * K n a - 2 * Y * (u * K (n-1) (a-2))
         + 2 * X * (v * K (n-1) a) - 4 * ((u*v-w) * K (n-2) (a-2)) = 0) :
    (n:Int)*w = u*v := by
  have m := cancel_mean n a X u (by omega) lo (by omega) par h
  have hy : X * Y * K n a - 2 * Y * (u * K (n-1) (a-2)) = 0 := by
    calc
      _ = Y * (X * K n a - 2 * (u * K (n-1) (a-2))) := by
        rw [Int.mul_sub]
        congr 1 <;> ac_rfl
      _ = 0 := by rw [h, Int.mul_zero]
  rw [hy, Int.zero_add, show 2 * X * (v * K (n-1) a) =
      2 * (X * v * K (n-1) a) by ac_rfl] at g
  have g' : X * v * K (n-1) a - 2 * ((u*v-w) * K (n-2) (a-2)) = 0 := by omega
  have b := cancel_mean (n-1) a (X*v) (u*v-w) (by omega) lo (by omega) par g'
  rw [show ((n-1 : Nat) : Int) = (n : Int) - 1 by omega, Int.sub_mul, Int.one_mul,
    ← Int.mul_assoc (n : Int) X v, m, Int.mul_assoc a u v, Int.mul_sub] at b
  have xv : X * v = a * w := by omega
  apply Int.eq_of_mul_eq_mul_left (show a ≠ 0 by omega)
  calc
    _ = (n : Int) * (a * w) := by ac_rfl
    _ = (n : Int) * (X * v) := by rw [xv]
    _ = a * (u * v) := by rw [← Int.mul_assoc, m, Int.mul_assoc]

end Queen75.Interp
