import Queen75.Complete
import Queen75.ZGrid

/-!
# The homogeneous diagonal product above the interpolation threshold

In each term of the coefficient sum, m of the r excess degrees go to
the column axis. The remaining r-m go to the row axis. Removing a
homogeneous diagonal factor changes the coefficient index by at most one.
-/
namespace Queen75.ZI
open Queen75.Unpaired

private theorem at_most_one {f : Nat → Int} {ms : List Nat} {r : Nat}
    (nd : ms.Nodup) (hz : ∀ m ∈ ms, m ≠ r → f m = 0) :
    (ms.map f).sum = if r ∈ ms then f r else 0 := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih ht (by
      intro n h; exact hz n (List.mem_cons_of_mem _ h))]
    by_cases h : m = r
    · subst m
      simp [hn]
    · rw [hz m List.mem_cons_self h]
      simp [Ne.symm h]

private theorem sum_add (ms : List Nat) (f g : Nat → Int) :
    (ms.map f).sum + (ms.map g).sum = (ms.map fun i => f i + g i).sum := by
  induction ms with
  | nil => simp
  | cons i ms ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_sub (ms : List Nat) (f g : Nat → Int) :
    (ms.map f).sum - (ms.map g).sum = (ms.map fun i => f i - g i).sum := by
  induction ms with
  | nil => simp
  | cons i ms ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem homogeneous_empty {xs ys : List Int} {i j r : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length)
    (deg : i+j+2 = xs.length+ys.length+r) (hk : k+i+1 = (xs.length:Int)) :
    test xs ys [] [] i j =
      wt xs * wt ys * ((List.range (r+1)).map fun m =>
        H xs m * H ys (r-m) * coeff 0 0 (k+m)).sum := by
  let p := if 0 < k then r+1 else (-k).toNat
  have off : ∀ m ∈ List.range (r+1), m ≠ p →
      H xs m * H ys (r-m) * coeff 0 0 (k+m) = 0 := by
    intro m hm ne
    have nz : k+m ≠ 0 := by unfold p at ne; split at ne <;> omega
    rw [coeff_zero, if_neg nz, Int.mul_zero]
  rw [test_nil, at_most_one (r := p) List.nodup_range off]
  simp only [List.mem_range]
  by_cases h : p < r+1
  · have z : k+p = 0 := by unfold p at h ⊢; split <;> split at h <;> omega
    rw [if_pos h, coeff_zero, if_pos z, Int.mul_one,
      ev_H (m := p) (by omega) px, ev_H (m := r-p) (by omega) py]
    ac_rfl
  rw [if_neg h, Int.mul_zero]
  have lt : i+1 < xs.length ∨ j+1 < ys.length := by
    unfold p at h
    split at h <;> omega
  rcases lt with h'|h'
  · rw [ev_low h', Int.zero_mul]
  · rw [ev_low h', Int.mul_zero]

/-- A coefficient formula for every nonnegative excess r. -/
theorem test_homogeneous_all {xs ys : List Int} {d s i j r : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length)
    (deg : d+s+i+j+2 = xs.length+ys.length+r) (hk : k+i+1 = (xs.length:Int)) :
    test xs ys (List.replicate d 0) (List.replicate s 0) i j =
      wt xs * wt ys * ((List.range (r+1)).map fun m =>
        H xs m * H ys (r-m) * coeff d s (k+m)).sum := by
  induction d generalizing i j k with
  | zero =>
    induction s generalizing i j k with
    | zero => exact homogeneous_empty px py (by omega) hk
    | succ s ih =>
      rw [List.replicate_succ, test_s, Int.zero_mul, Int.sub_zero,
        ih (i := i) (j := j+1) (k := k) (by omega) hk,
        ih (i := i+1) (j := j) (k := k-1) (by omega) (by omega),
        ← Int.mul_add, sum_add]
      apply congrArg (fun z : Int => wt xs * wt ys * z)
      apply congrArg List.sum
      apply List.map_congr_left
      intro m hm
      rw [coeff_s, Int.mul_add, show k-1+m = k+m-1 by omega]
  | succ d ih =>
    rw [List.replicate_succ, test_d, Int.zero_mul, Int.sub_zero,
      ih (i := i) (j := j+1) (k := k) (by omega) hk,
      ih (i := i+1) (j := j) (k := k-1) (by omega) (by omega),
      ← Int.mul_sub, sum_sub]
    apply congrArg (fun z : Int => wt xs * wt ys * z)
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    rw [coeff_d, Int.mul_sub, show k-1+m = k+m-1 by omega]

/-- The range needed for the fourth-moment argument. -/
theorem test_homogeneous {xs ys : List Int} {d s i j r : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length) (_hr : r ≤ 4)
    (deg : d+s+i+j+2 = xs.length+ys.length+r) (hk : k+i+1 = (xs.length:Int)) :
    test xs ys (List.replicate d 0) (List.replicate s 0) i j =
      wt xs * wt ys * ((List.range (r+1)).map fun m =>
        H xs m * H ys (r-m) * coeff d s (k+m)).sum :=
  test_homogeneous_all px py deg hk

end Queen75.ZI
