import Std

/-! Signed elementary symmetric functions and the polynomial of a list of roots. -/
namespace Queen75.ZI

/-- The coefficient at degree length minus r, including its sign. -/
def E : List Int → Nat → Int
  | _, 0 => 1
  | [], _+1 => 0
  | a::xs, r+1 => E xs (r+1) - a*E xs r

/-- Product of the monic factors associated with xs. -/
def prod : List Int → Int → Int
  | [], _ => 1
  | a::xs, x => (x-a)*prod xs x

theorem E_zero (xs : List Int) : E xs 0 = 1 := by cases xs <;> rfl

theorem E_one (xs : List Int) : E xs 1 = -xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [E,ih,E_zero,Int.mul_one,List.sum_cons]
    omega

theorem E_hi (xs : List Int) (r : Nat) (h : xs.length < r) : E xs r = 0 := by
  induction xs generalizing r with
  | nil => cases r with
    | zero => omega
    | succ r => rfl
  | cons a xs ih =>
    rw [List.length_cons] at h
    cases r with
    | zero => omega
    | succ r =>
      rw [E,ih _ (by omega),ih _ (by omega),Int.mul_zero,Int.sub_zero]

theorem E_neg (xs : List Int) (r : Nat) :
    E (xs.map Neg.neg) r = (-1:Int)^r * E xs r := by
  induction xs generalizing r with
  | nil =>
    cases r with
    | zero => rfl
    | succ r => simp only [List.map_nil,E,Int.mul_zero]
  | cons a xs ih =>
    cases r with
    | zero => rw [E_zero,E_zero,Int.pow_zero,Int.one_mul]
    | succ r =>
      rw [List.map_cons,E,E,ih,ih,Int.pow_succ,Int.mul_neg,Int.mul_one,
        Int.neg_mul,Int.neg_mul,Int.neg_mul,Int.mul_sub,Int.mul_left_comm a]
      omega

theorem prod_zero (xs : List Int) (x : Int) : prod xs x = 0 ↔ x ∈ xs := by
  induction xs with
  | nil => simp [prod]
  | cons a xs ih =>
    rw [prod,Int.mul_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

theorem prod_replicate_zero (n : Nat) (x : Int) :
    prod (List.replicate n 0) x = x^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,prod,Int.sub_zero,ih,Int.pow_succ']


private theorem omit_last {α : Type} (l : List α) (f : α → Int) (z : α)
    (hz : f z = 0) : ((l ++ [z]).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp [hz]
  | cons y l ih => rw [List.cons_append,List.map_cons,List.sum_cons,ih]; rfl

private theorem sum_mul (l : List Nat) (f : Nat → Int) (x : Int) :
    (l.map (fun i => x * f i)).sum = x * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Int.mul_add]

private theorem sum_sub_mul (l : List Nat) (f g : Nat → Int) (x : Int) :
    (l.map (fun i => f (i+1) - x * g i)).sum =
      (l.map (fun i => f (i+1))).sum - x * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons,Int.mul_add]
    omega

/-- In the expansion for xs, raising every exponent by one amounts to
multiplication by x. The extra constant term vanishes by E_hi. -/
private theorem shift (xs : List Int) (x : Int) :
    ((List.range (xs.length+1+1)).map fun i => E xs i * x^(xs.length+1-i)).sum =
    x * ((List.range (xs.length+1)).map fun i => E xs i * x^(xs.length-i)).sum := by
  rw [List.range_succ,omit_last _ _ _ (by rw [E_hi xs _ (by omega),Int.zero_mul]),
    ← sum_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show xs.length+1-i = xs.length-i+1 by omega,Int.pow_succ',
      Int.mul_left_comm]

theorem prod_expand (xs : List Int) (x : Int) :
    prod xs x = ((List.range (xs.length+1)).map fun m => E xs m * x^(xs.length-m)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let f := fun i => E xs i * x^(xs.length+1-i)
    let g := fun i => E xs i * x^(xs.length-i)
    have start : E (a::xs) 0*x^(xs.length+1-0) = f 0 := by
      unfold f; rw [E_zero,E_zero]
    have step (i : Nat) :
        E (a::xs) (i+1)*x^(xs.length+1-(i+1)) = f (i+1) - a*g i := by
      unfold f g
      rw [E,Int.sub_mul,Int.mul_assoc a,Nat.add_sub_add_right]
    rw [prod,ih,Int.sub_mul,← shift,List.length_cons]
    change ((List.range (xs.length+1+1)).map f).sum -
      a*((List.range (xs.length+1)).map g).sum = _
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,
        List.map_cons,List.sum_cons,List.map_map,start]
    simp only [Function.comp_def,step]
    rw [sum_sub_mul, Int.add_sub_assoc]
/-- Equal lists of coefficients imply equal sets of integer roots. -/
theorem mem_of_E {xs ys : List Int} (hl : xs.length = ys.length)
    (he : ∀ m, m ≤ xs.length → E xs m = E ys m) (x : Int) :
    x ∈ xs ↔ x ∈ ys := by
  rw [← prod_zero,← prod_zero,prod_expand,prod_expand,← hl]
  apply iff_of_eq
  apply congrArg (fun z : Int => z = 0)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [he i (by have := List.mem_range.mp hi; omega)]

end Queen75.ZI
