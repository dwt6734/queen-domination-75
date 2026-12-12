import Queen75.WideEnergy

/-!
# Complete homogeneous symmetric functions and signed elementary coefficients

Use the recurrence that separates the first variable. This agrees
directly with the interpolation recurrence and works at every order.
The reciprocal-polynomial formulas are provided through order four.
-/
namespace Queen75.ZI
open Queen75.Even

def H : List Int → Nat → Int
  | _, 0 => 1
  | [], _+1 => 0
  | a::xs, n+1 => H xs (n+1) + a*H (a::xs) n

theorem H_zero (xs : List Int) : H xs 0 = 1 := by rw [H]

private theorem H_single (x : Int) (m : Nat) : H [x] m = x^m := by
  induction m with
  | zero => rw [H_zero,Int.pow_zero]
  | succ m ih => rw [H,H,ih,Int.zero_add,Int.pow_succ,Int.mul_comm]

/-- The scaled divided difference at every nonnegative excess degree. -/
theorem ev_H {xs : List Int} {i m : Nat} (hi : i+1 = xs.length+m) (pos : 0 < xs.length) :
    eval xs (fun x => x^i) = wt xs * H xs m := by
  induction xs generalizing i m with
  | nil => simp at pos
  | cons x xs ih =>
    cases xs with
    | nil =>
      have he : i=m := by simp only [List.length_cons,List.length_nil] at hi; omega
      rw [he,H_single,show wt [x] = 1 by rfl,Int.one_mul]
      simp [eval]
    | cons y ys =>
      induction m generalizing i with
      | zero => rw [H_zero,Int.mul_one,ev_top (by omega)]
      | succ m step =>
        cases i with
        | zero => omega
        | succ i =>
          have hl : (x::y::ys).length = (y::ys).length + 1 := rfl
          rw [ev_pow,ih (m:=m+1) (by omega) (by simp),step (by omega),
            H.eq_3 x (y::ys) m, Int.mul_add, ← Int.mul_assoc, ← wt.eq_2 x (y::ys), Int.mul_left_comm x]

def cube (xs : List Int) := (xs.map (fun x => x^3)).sum
def fourth (xs : List Int) := (xs.map (fun x => x^4)).sum

/- First put monomials into a common order, then move numeral factors
   to the front so that omega can compare the coefficients. -/
local macro "moment_ring" : tactic =>
  `(tactic| (
    try simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
      Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub,
      Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    try simp only [Int.mul_comm _ 2, Int.mul_left_comm _ 2]
    try simp only [Int.mul_comm _ 3, Int.mul_left_comm _ 3]
    try simp only [Int.mul_comm _ 4, Int.mul_left_comm _ 4]
    try simp only [Int.mul_comm _ 6, Int.mul_left_comm _ 6]
    try simp only [Int.mul_comm _ 8, Int.mul_left_comm _ 8]
    try simp only [Int.mul_comm _ 12, Int.mul_left_comm _ 12]
    try simp only [Int.mul_comm _ 24, Int.mul_left_comm _ 24]
    omega))

theorem H_one (xs : List Int) : H xs 1 = xs.sum := by
  induction xs with
  | nil => rw [H]; rfl
  | cons x xs ih =>
    rw [H.eq_3 x xs 0,H_zero,Int.mul_one,List.sum_cons,show (0:Nat)+1 = 1 by rfl,ih]
    omega

theorem H_two (xs : List Int) : H xs 2 = xs.sum * H xs 1 - E xs 2 := by
  induction xs with
  | nil => simp [H,E]
  | cons x xs ih =>
    rw [H.eq_3 x xs 1,E.eq_3 x xs 1,H_one,List.sum_cons,E_one]
    rw [H_one] at ih
    simp only [show (1:Nat)+1 = 2 by rfl]
    rw [ih]
    moment_ring

theorem H_three (xs : List Int) :
    H xs 3 = xs.sum * H xs 2 - E xs 2 * H xs 1 - E xs 3 := by
  induction xs with
  | nil => simp [H,E]
  | cons x xs ih =>
    rw [H.eq_3 x xs 2,H.eq_3 x xs 1,E.eq_3 x xs 1,E.eq_3 x xs 2,
      H_one,List.sum_cons,E_one]
    rw [H_one] at ih
    simp only [show (1:Nat)+1 = 2 by rfl,show (2:Nat)+1 = 3 by rfl]
    rw [ih]
    moment_ring

theorem H_four (xs : List Int) :
    H xs 4 = xs.sum * H xs 3 - E xs 2 * H xs 2 - E xs 3 * H xs 1 - E xs 4 := by
  induction xs with
  | nil => simp [H,E]
  | cons x xs ih =>
    rw [H.eq_3 x xs 3,H.eq_3 x xs 2,H.eq_3 x xs 1,
      E.eq_3 x xs 1,E.eq_3 x xs 2,E.eq_3 x xs 3,H_one,List.sum_cons,E_one]
    rw [H_one] at ih
    simp only [show (1:Nat)+1 = 2 by rfl,show (2:Nat)+1 = 3 by rfl,show (3:Nat)+1 = 4 by rfl]
    rw [ih]
    moment_ring

private theorem cube_cons (x : Int) (xs : List Int) : cube (x::xs) = x^3 + cube xs := rfl
private theorem fourth_cons (x : Int) (xs : List Int) : fourth (x::xs) = x^4 + fourth xs := rfl
private theorem sq_cons (x : Int) (xs : List Int) : sq (x::xs) = x*x + sq xs := rfl

theorem six_E_three (xs : List Int) :
    6 * E xs 3 = -xs.sum^3 + 3*xs.sum*sq xs - 2*cube xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : 6 * E (x::xs) 3 = 6 * E xs 3 - 3*x*(2 * E xs 2) := by
      rw [E.eq_3 x xs 2,show (2:Nat)+1 = 3 by rfl]
      moment_ring
    rw [step,ih,twice_E_two,List.sum_cons,sq_cons,cube_cons]
    moment_ring

theorem twentyfour_E_four (xs : List Int) :
    24 * E xs 4 = xs.sum^4 - 6*xs.sum^2*sq xs + 3*(sq xs)^2 + 8*xs.sum*cube xs - 6*fourth xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : 24 * E (x::xs) 4 = 24 * E xs 4 - 4*x*(6 * E xs 3) := by
      rw [E.eq_3 x xs 3,show (3:Nat)+1 = 4 by rfl]
      moment_ring
    rw [step,ih,six_E_three,List.sum_cons,sq_cons,cube_cons,fourth_cons]
    moment_ring

theorem E_mul0 (xs : List Int) : 24 * E xs 0 = 24 := by rw [E_zero,Int.mul_one]
theorem E_mul1 (xs : List Int) : 24 * E xs 1 = -(24 * xs.sum) := by rw [E_one,Int.mul_neg]
theorem E_mul2 (xs : List Int) : 24 * E xs 2 = 12 * (xs.sum^2 - sq xs) := by
  have h := twice_E_two xs
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
  omega
theorem E_mul3 (xs : List Int) :
    24 * E xs 3 = 4 * (-xs.sum^3 + 3*xs.sum*sq xs - 2*cube xs) := by
  have h := six_E_three xs
  omega
theorem E_mul4 (xs : List Int) :
    24 * E xs 4 = xs.sum^4 - 6*xs.sum^2*sq xs + 3*(sq xs)^2 + 8*xs.sum*cube xs - 6*fourth xs :=
  twentyfour_E_four xs

theorem H_mul0 (xs : List Int) : 24 * H xs 0 = 24 := by rw [H_zero,Int.mul_one]
theorem H_mul1 (xs : List Int) : 24 * H xs 1 = 24 * xs.sum := by rw [H_one]
theorem H_mul2 (xs : List Int) : 24 * H xs 2 = 12 * (xs.sum^2 + sq xs) := by
  rw [H_two,H_one,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
  have h := twice_E_two xs
  omega

theorem H_mul3 (xs : List Int) :
    24 * H xs 3 = 4 * (xs.sum^3 + 3*xs.sum*sq xs + 2*cube xs) := by
  induction xs with
  | nil => rw [H]; rfl
  | cons x xs ih =>
    rw [H.eq_3 x xs 2,show (2:Nat)+1 = 3 by rfl,Int.mul_add,
      Int.mul_left_comm 24 x,ih,H_mul2,List.sum_cons,sq_cons,cube_cons]
    moment_ring

theorem H_mul4 (xs : List Int) :
    24 * H xs 4 = xs.sum^4 + 6*xs.sum^2*sq xs + 3*(sq xs)^2 + 8*xs.sum*cube xs + 6*fourth xs := by
  induction xs with
  | nil => rw [H]; rfl
  | cons x xs ih =>
    rw [H.eq_3 x xs 3,show (3:Nat)+1 = 4 by rfl,Int.mul_add,
      Int.mul_left_comm 24 x,ih,H_mul3,List.sum_cons,sq_cons,cube_cons,fourth_cons]
    moment_ring

end Queen75.ZI
