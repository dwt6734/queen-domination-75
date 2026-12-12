import Std

/-!
# Integral interpolation with signed nodes

The functional is the divided difference multiplied by the Vandermonde
product. Its recursion uses cofactors, so no division or field extension
is needed. The monomial identities hold even when nodes repeat.
Distinctness enters only in the proof of nonvanishing of the weight.
-/

namespace Queen75.ZI

private def den (x : Int) : List Int → Int
  | [] => 1
  | y :: ys => (y - x) * den x ys

/-- Product of all pairwise differences, in list order. -/
def wt : List Int → Int
  | [] => 1
  | x :: xs => den x xs * wt xs

/-- Divided difference scaled by the product of pairwise differences.
At repeated nodes the same integral recursion still makes sense. -/
def eval : List Int → (Int → Int) → Int
  | [], _ => 0
  | [x], f => f x
  | x :: y :: ys, f =>
    eval (y :: ys) (fun t => den x ((y :: ys).erase t) * (f t - f x))

private theorem den_ne {x : Int} {xs : List Int} (h : x ∉ xs) :
    den x xs ≠ 0 := by
  induction xs with
  | nil => simp [den]
  | cons a as ih =>
    have h₁ : x ≠ a := fun h' => h (List.mem_cons.mpr (.inl h'))
    have h₂ : x ∉ as := fun ha => h (List.mem_cons.mpr (.inr ha))
    rw [den]
    exact Int.mul_ne_zero (by omega) (ih h₂)

theorem wt_ne {xs : List Int} (nd : xs.Nodup) (pos : 0 < xs.length) : wt xs ≠ 0 := by
  induction xs with
  | nil => simp at pos
  | cons x xs ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp nd
    rw [wt]
    apply Int.mul_ne_zero (den_ne hne)
    cases xs with
    | nil => simp [wt]
    | cons y ys => exact ih hn (by simp)

theorem ev_add (xs : List Int) (f g : Int → Int) :
    eval xs (fun x => f x + g x) = eval xs f + eval xs g := by
  induction xs generalizing f g with
  | nil => simp [eval]
  | cons x xs ih =>
    cases xs with
    | nil => simp [eval]
    | cons y ys =>
      rw [eval, eval, eval, ← ih]
      apply congrArg (eval (y :: ys))
      funext t
      rw [← Int.mul_add]
      exact congrArg _ (by omega)

theorem ev_mul (xs : List Int) (a : Int) (f : Int → Int) :
    eval xs (fun x => a * f x) = a * eval xs f := by
  induction xs generalizing f with
  | nil => simp [eval]
  | cons x xs ih =>
    cases xs with
    | nil => simp [eval]
    | cons y ys =>
      rw [eval, eval, ← ih]
      apply congrArg (eval (y :: ys))
      funext t
      rw [← Int.mul_sub, Int.mul_left_comm]

private theorem ev_congr {xs : List Int} {f g : Int → Int} (h : ∀ x ∈ xs, f x = g x) :
    eval xs f = eval xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    cases xs with
    | nil => simpa [eval] using hx
    | cons y ys =>
      rw [eval, eval]
      apply ih
      intro t ht
      rw [hx, h t (List.mem_cons.mpr (.inr ht))]

theorem ev_zero {xs : List Int} {f : Int → Int} (h : ∀ x ∈ xs, f x = 0) :
    eval xs f = 0 := by
  calc
    eval xs f = eval xs (fun t => 0 * f t) :=
      ev_congr (by intro t ht; simp [h t ht])
    _ = 0 := by rw [ev_mul, Int.zero_mul]

/-- The cofactor used by the recursion removes just one copy of the node. -/
private theorem den_erase (x : Int) {t : Int} {xs : List Int} (ht : t ∈ xs) :
    den x (xs.erase t) * (t - x) = den x xs := by
  induction xs with
  | nil => simp at ht
  | cons y ys ih =>
    by_cases h : y = t
    · subst y
      rw [List.erase_cons_head, den, Int.mul_comm]
    · rw [List.erase_cons_tail (by simpa using h), den, den, Int.mul_assoc]
      rw [ih ((List.mem_cons.mp ht).resolve_left (Ne.symm h))]

/-- A factor vanishing at the first node lowers the order of interpolation. -/
private theorem ev_shift (x y : Int) (ys : List Int) (f : Int → Int) :
    eval (x :: y :: ys) (fun t => (t - x) * f t) =
      den x (y :: ys) * eval (y :: ys) f := by
  rw [eval, ← ev_mul]
  apply ev_congr
  intro t ht
  rw [Int.sub_self, Int.zero_mul, Int.sub_zero, ← Int.mul_assoc, den_erase x ht]

theorem ev_pow (x y : Int) (ys : List Int) (i : Nat) :
    eval (x :: y :: ys) (fun t => t ^ (i + 1)) =
      den x (y :: ys) * eval (y :: ys) (fun t => t ^ i) +
        x * eval (x :: y :: ys) (fun t => t ^ i) := by
  rw [← ev_shift, ← ev_mul, ← ev_add]
  apply congrArg (eval (x :: y :: ys))
  funext t
  rw [Int.pow_succ, Int.sub_mul, Int.sub_add_cancel, Int.mul_comm]

/-- All powers below the interpolation order are annihilated. -/
theorem ev_low {xs : List Int} {i : Nat} (h : i + 1 < xs.length) :
    eval xs (fun x => x ^ i) = 0 := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ =>
      rw [eval]
      apply ev_zero
      intros
      simp [Int.pow_zero]
  | succ i ih =>
    match xs with
    | [] => simp at h
    | [_] => simp at h
    | x :: y :: ys =>
      simp only [List.length_cons] at h
      rw [ev_pow, ih (by simp only [List.length_cons]; omega),
        ih (by simp only [List.length_cons]; omega)]
      simp

/-- The power at the interpolation order yields the Vandermonde product. -/
theorem ev_top {xs : List Int} {i : Nat} (h : i + 1 = xs.length) :
    eval xs (fun x => x ^ i) = wt xs := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] => simp at h
    | [_] => simp [eval, wt, den, Int.pow_zero]
    | _ :: _ :: _ => simp at h
  | succ i ih =>
    match xs with
    | [] => simp at h
    | [_] => simp at h
    | x :: y :: ys =>
      simp only [List.length_cons] at h
      rw [ev_pow, ih (by simp only [List.length_cons]; omega),
        ev_low (by simp only [List.length_cons]; omega), wt.eq_2 x (y :: ys)]
      simp

/-- One order higher, the extra factor is the sum of the nodes. -/
theorem ev_next {xs : List Int} {i : Nat} (h : i = xs.length) (pos : 0 < xs.length) :
    eval xs (fun x => x ^ i) = wt xs * xs.sum := by
  induction i generalizing xs with
  | zero => omega
  | succ i ih =>
    match xs with
    | [] => simp at pos
    | [x] =>
      simp at h
      simp [h, eval, wt, den, Int.pow_succ, Int.pow_zero]
    | x :: y :: ys =>
      simp only [List.length_cons] at h
      rw [ev_pow, ih (by simp only [List.length_cons]; omega) (by simp),
        ev_top (by simp only [List.length_cons]; omega), wt.eq_2 x (y :: ys)]
      conv =>
        rhs
        rw [List.sum_cons, Int.mul_add]
      rw [← Int.mul_assoc, Int.add_comm, Int.mul_comm x]

end Queen75.ZI
