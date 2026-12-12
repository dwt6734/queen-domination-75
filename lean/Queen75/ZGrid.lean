import Queen75.ZInterp
import Queen75.Roots
import Queen75.Unpaired

/-!
# Interpolation on grids of signed integer coordinates

For independent lists of difference and sum labels we evaluate the
covering product against a test monomial. The recurrences are also
valid for linear combinations of such evaluations. This permits a
comparison of two grids by the same leading-term argument.
-/
namespace Queen75.ZI
open Queen75.Unpaired

def Cover (xs ys ds ss : List Int) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, y-x ∈ ds ∨ y+x ∈ ss

def test (xs ys ds ss : List Int) (i j : Nat) : Int :=
  eval xs (fun x => eval ys (fun y => x^i * y^j * prod ds (y-x) * prod ss (y+x)))

theorem test_zero {xs ys ds ss : List Int} (cov : Cover xs ys ds ss) (i j : Nat) :
    test xs ys ds ss i j = 0 := by
  apply ev_zero
  intro x hx
  apply ev_zero
  intro y hy
  rcases cov x hx y hy with hd|hs
  · rw [(prod_zero ds _).mpr hd, Int.mul_zero, Int.zero_mul]
  · rw [(prod_zero ss _).mpr hs, Int.mul_zero]

theorem test_nil (xs ys : List Int) (i j : Nat) :
    test xs ys [] [] i j = eval xs (fun x => x^i) * eval ys (fun y => y^j) := by
  unfold test
  simp only [prod, Int.mul_one, ev_mul]
  rw [Int.mul_comm (eval xs _), ← ev_mul]
  apply congrArg (eval xs)
  funext x
  rw [Int.mul_comm]

private theorem sub_eval_grid (xs : List Int) (f g : Int → Int) :
    eval xs (fun x => f x - g x) = eval xs f - eval xs g := by
  have h := ev_add xs f (fun x => -1 * g x)
  rw [ev_mul xs (-1) g] at h
  simpa only [Int.sub_eq_add_neg, Int.neg_one_mul] using h

private theorem expand_d (x y d p q : Int) (i j : Nat) :
    x^i * y^j * ((y-x-d) * p) * q =
      x^i * y^(j+1) * p * q - x^(i+1) * y^j * p * q - d * (x^i * y^j * p * q) := by
  simp only [Int.pow_succ, Int.sub_mul, Int.mul_sub]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

private theorem expand_s (x y s p q : Int) (i j : Nat) :
    x^i * y^j * p * ((y+x-s) * q) =
      x^i * y^(j+1) * p * q + x^(i+1) * y^j * p * q - s * (x^i * y^j * p * q) := by
  simp only [Int.pow_succ, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

theorem test_d (xs ys : List Int) (d : Int) (ds ss : List Int) (i j : Nat) :
    test xs ys (d::ds) ss i j = test xs ys ds ss i (j+1) - test xs ys ds ss (i+1) j
      - d * test xs ys ds ss i j := by
  unfold test
  simp only [prod, expand_d, sub_eval_grid, ev_mul]

theorem test_s (xs ys : List Int) (s : Int) (ds ss : List Int) (i j : Nat) :
    test xs ys ds (s::ss) i j = test xs ys ds ss i (j+1) + test xs ys ds ss (i+1) j
      - s * test xs ys ds ss i j := by
  unfold test
  simp only [prod, expand_s, ev_add, sub_eval_grid, ev_mul]

/-- Removing one label is equivalent to multiplying the test monomial by
its linear factor. The empty product has a single critical monomial. -/
structure TestRec (Q : List Int → List Int → Nat → Nat → Int) (a b : Nat)
    (w : Int) : Prop where
  base : ∀ i j, i + j + 2 ≤ a + b →
    Q [] [] i j = if i+1 = a ∧ j+1 = b then w else 0
  dstep : ∀ d ds ss i j,
    Q (d::ds) ss i j = Q ds ss i (j+1) - Q ds ss (i+1) j - d * Q ds ss i j
  sstep : ∀ s ds ss i j,
    Q ds (s::ss) i j = Q ds ss i (j+1) + Q ds ss (i+1) j - s * Q ds ss i j

namespace TestRec
variable {Q : List Int → List Int → Nat → Nat → Int} {a b : Nat} {w : Int}

theorem low (R : TestRec Q a b w) (ds ss : List Int) (i j : Nat)
    (h : ds.length + ss.length + i + j + 2 < a + b) : Q ds ss i j = 0 := by
  induction ds generalizing i j with
  | nil =>
    induction ss generalizing i j with
    | nil =>
      simp only [List.length_nil] at h
      rw [R.base i j (by omega), if_neg (by omega)]
    | cons s ss ih =>
      rw [List.length_cons] at h
      rw [R.sstep, ih i (j+1) (by omega), ih (i+1) j (by omega), ih i j (by omega)]
      simp
  | cons d ds ih =>
    rw [List.length_cons] at h
    rw [R.dstep, ih i (j+1) (by omega), ih (i+1) j (by omega), ih i j (by omega)]
    simp

theorem top (R : TestRec Q a b w) (ds ss : List Int) (i j : Nat) (k : Int)
    (h : ds.length + ss.length + i + j + 2 = a + b)
    (hk : k + i + 1 = (a:Int)) :
    Q ds ss i j = w * coeff ds.length ss.length k := by
  induction ds generalizing i j k with
  | nil =>
    induction ss generalizing i j k with
    | nil =>
      simp only [List.length_nil] at h
      rw [R.base i j (by omega), List.length_nil, coeff_zero]
      by_cases z : k = 0
      · rw [if_pos (show i+1 = a ∧ j+1 = b by omega), if_pos z, Int.mul_one]
      · rw [if_neg (show ¬ (i+1 = a ∧ j+1 = b) by omega), if_neg z, Int.mul_zero]
    | cons s ss ih =>
      rw [List.length_cons] at h
      rw [R.sstep, ih i (j+1) k (by omega) hk, ih (i+1) j (k-1) (by omega) (by omega),
        R.low [] ss i j (by omega), Int.mul_zero, Int.sub_zero, List.length_cons,
        coeff_s, Int.mul_add]
  | cons d ds ih =>
    rw [List.length_cons] at h
    rw [R.dstep, ih i (j+1) k (by omega) hk, ih (i+1) j (k-1) (by omega) (by omega),
      R.low ds ss i j (by omega), Int.mul_zero, Int.sub_zero, List.length_cons,
      coeff_d, Int.mul_sub]

end TestRec

theorem test_rec (xs ys : List Int) :
    TestRec (test xs ys) xs.length ys.length (wt xs * wt ys) := by
  refine ⟨?_, test_d xs ys, test_s xs ys⟩
  intro i j h
  rw [test_nil]
  split
  · next he => rw [ev_top he.1, ev_top he.2]
  · rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt, Int.zero_mul]
    · rw [ev_low lt, Int.mul_zero]

theorem test_low (xs ys ds ss : List Int) (i j : Nat)
    (h : ds.length + ss.length + i + j + 2 < xs.length + ys.length) :
    test xs ys ds ss i j = 0 := by
  exact (test_rec xs ys).low ds ss i j h

theorem test_top (xs ys ds ss : List Int) (i j : Nat) (k : Int)
    (h : ds.length + ss.length + i + j + 2 = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys ds ss i j = wt xs * wt ys * coeff ds.length ss.length k := by
  exact (test_rec xs ys).top ds ss i j k h hk

end Queen75.ZI
