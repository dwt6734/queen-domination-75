import Queen75.Interpolation
import Queen75.Frame

namespace Queen75.Interp

private def P (x y : Nat) : List Cell → Int
  | [] => 1
  | q :: qs => (((x : Int) - q.1)^2 - ((y : Int) - q.2)^2) * P x y qs

/-- Apply the two scaled interpolation functionals to x^i y^j times the
product of the paired diagonal factors of the queens. -/
def T (xs ys : List Nat) (qs : List Cell) (i j : Nat) : Int :=
  eval xs (fun x => eval ys (fun y => (x : Int)^i * (y : Int)^j * P x y qs))

private theorem P_zero (x y : Nat) (qs : List Cell)
    (h : ∃ q ∈ qs, q.1 + y = x + q.2 ∨ q.1 + q.2 = x + y) :
    P x y qs = 0 := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    obtain ⟨r,hr,hit⟩ := h
    rw [P]
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      have e : ((x : Int) - q.1)^2 = ((y : Int) - q.2)^2 := by
        rcases hit with a|b
        · rw [show (x : Int) - q.1 = (y : Int) - q.2 by omega]
        · rw [show (x : Int) - q.1 = -((y : Int) - q.2) by omega]
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul_neg]
      rw [e, Int.sub_self, Int.zero_mul]
    · rw [ih ⟨r,ht,hit⟩, Int.mul_zero]

/-- Diagonal coverage makes the product vanish on every interpolation node. -/
theorem T_zero {xs ys : List Nat} {qs : List Cell} (cov : GridCovered xs ys qs)
    (i j : Nat) : T xs ys qs i j = 0 := by
  apply ev_zero
  intro x hx
  apply ev_zero
  intro y hy
  rw [P_zero x y qs (cov x hx y hy), Int.mul_zero]

theorem T_nil (xs ys : List Nat) (i j : Nat) :
    T xs ys [] i j = eval xs (fun x => (x:Int)^i) * eval ys (fun y => (y:Int)^j) := by
  unfold T
  simp only [P, Int.mul_one, ev_mul]
  rw [Int.mul_comm (eval xs _), ← ev_mul]
  apply congrArg (eval xs)
  funext x
  rw [Int.mul_comm]

private theorem ev_sub (xs : List Nat) (f g : Nat → Int) :
    eval xs (fun x => f x - g x) = eval xs f - eval xs g := by
  have h := ev_add xs f (fun x => -1 * g x)
  rw [ev_mul xs (-1) g] at h
  simpa only [Int.sub_eq_add_neg, Int.neg_one_mul] using h

private theorem sq_diff (x u : Int) :
    (x-u)^2 = x*x - 2*u*x + u*u := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul,
    Int.mul_sub, Int.mul_sub, Int.mul_comm x u, Int.mul_assoc]
  omega

private theorem expansion (x y u v p : Int) (i j : Nat) :
    x^i * y^j * (((x-u)^2 - (y-v)^2) * p) =
      x^(i+2) * y^j * p - x^i * y^(j+2) * p
      - 2 * u * (x^(i+1) * y^j * p) + 2 * v * (x^i * y^(j+1) * p)
      + (u*u - v*v) * (x^i * y^j * p) := by
  have e : (x-u)^2 - (y-v)^2 = x*x - y*y - 2*u*x + 2*v*y + (u*u - v*v) := by
    rw [sq_diff, sq_diff]
    omega
  rw [e]
  simp only [Int.pow_succ, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  congr 1
  · congr 1
    · congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl
    · ac_rfl
  · congr 1 <;> ac_rfl

/-- Adjoining one queen shifts the test monomial by at most two degrees. -/
theorem T_cons (xs ys : List Nat) (q : Cell) (qs : List Cell) (i j : Nat) :
    T xs ys (q :: qs) i j = T xs ys qs (i+2) j - T xs ys qs i (j+2)
      - 2 * (q.1:Int) * T xs ys qs (i+1) j + 2 * (q.2:Int) * T xs ys qs i (j+1)
      + ((q.1:Int)*(q.1:Int) - (q.2:Int)*(q.2:Int)) * T xs ys qs i j := by
  unfold T
  simp only [P, expansion, ev_add, ev_sub, ev_mul]

end Queen75.Interp
