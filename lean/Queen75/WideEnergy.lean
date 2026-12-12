import Queen75.LabelDiff
import Queen75.Even

namespace Queen75.ZI
open Queen75.Unpaired

/-!
# The centred second moments of a tight diagonal cover (I.9)

At two degrees above the interpolation threshold, the homogeneous
product contributes terms from the two axes. The first variation
in each label list is of order two as all four lists have sum zero.
No symmetry of any of these lists is assumed.
-/

/-- Newton's identity with the sign convention of the monic root polynomial. -/
theorem twice_E_two (xs : List Int) :
    2 * E xs 2 = xs.sum * xs.sum - Even.sq xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have sq : Even.sq (x::xs) = x*x + Even.sq xs := rfl
    rw [E, E_one, show (1:Nat)+1 = 2 by rfl, sq, List.sum_cons, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.mul_comm xs.sum x, Int.mul_neg x]
    omega

private def h₂ (xs : List Int) := xs.sum * xs.sum - E xs 2

private theorem h₂_cons (x : Int) (xs : List Int) :
    h₂ (x::xs) = h₂ xs + x*(x::xs).sum := by
  unfold h₂
  rw [E, E_one, show (1:Nat)+1 = 2 by rfl, List.sum_cons, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xs.sum x,
    Int.mul_neg x]
  omega

/-- Two degrees beyond the interpolation order gives the complete
homogeneous symmetric polynomial of degree two. -/
theorem ev_second {xs : List Int} {i : Nat} (h : i = xs.length+1)
    (pos : 0 < xs.length) :
    eval xs (fun x => x^i) = wt xs * (xs.sum * xs.sum - E xs 2) := by
  change eval xs (fun x => x^i) = wt xs * h₂ xs
  induction xs generalizing i with
  | nil => simp at pos
  | cons x xs ih =>
    cases xs with
    | nil =>
      subst i
      rw [show wt [x] = 1 by rfl]
      simp [h₂,eval,E,Int.pow_succ,Int.pow_zero]
    | cons y ys =>
      subst i
      rw [ev_pow, ih (by simp only [List.length_cons]) (by simp),
        ev_next rfl (by simp), h₂_cons x, Int.mul_add,
        ← Int.mul_assoc, ← wt.eq_2 x (y::ys), Int.mul_left_comm x]

private theorem empty_test {xs ys : List Int} (i j : Nat) (k : Int)
    (sx : xs.sum = 0) (sy : ys.sum = 0)
    (px : 0 < xs.length) (py : 0 < ys.length)
    (h : i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys [] [] i j =
      -(wt xs * wt ys * (E xs 2 * coeff 0 0 (k+2) + E ys 2 * coeff 0 0 k)) := by
  rw [test_nil, coeff_zero, coeff_zero]
  by_cases x : k + 2 = 0
  · rw [if_pos x, if_neg (show k ≠ 0 by omega), ev_second (by omega) px,
      ev_top (xs := ys) (by omega), sx]
    simp only [Int.zero_mul, Int.zero_sub, Int.mul_one, Int.mul_zero, Int.add_zero,
      Int.mul_neg, Int.neg_mul]
    rw [Int.mul_right_comm]
  rw [if_neg x]
  by_cases y : k = 0
  · rw [if_pos y, ev_top (xs := xs) (by omega), ev_second (by omega) py, sy]
    simp only [Int.zero_mul, Int.zero_sub, Int.mul_one, Int.mul_zero, Int.zero_add,
      Int.mul_neg, Int.mul_assoc]
  rw [if_neg y]
  simp only [Int.mul_zero, Int.add_zero, Int.neg_zero]
  rcases (show i+1 < xs.length ∨ j+1 < ys.length ∨ i = xs.length by omega) with lt|lt|mid
  · rw [ev_low lt, Int.zero_mul]
  · rw [ev_low lt, Int.mul_zero]
  · rw [ev_next mid px, sx, Int.mul_zero, Int.zero_mul]

/-- For a homogeneous product the terms two degrees above the threshold
come only from the two axis polynomials. A factor of each first moment
would occur in the mixed term, so that term vanishes. -/
theorem homogeneous_second {xs ys : List Int} (d s i j : Nat) (k : Int)
    (sx : xs.sum = 0) (sy : ys.sum = 0)
    (px : 0 < xs.length) (py : 0 < ys.length)
    (h : d + s + i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys (List.replicate d 0) (List.replicate s 0) i j =
      -(wt xs * wt ys * (E xs 2 * coeff d s (k+2) + E ys 2 * coeff d s k)) := by
  induction d generalizing i j k with
  | zero =>
    induction s generalizing i j k with
    | zero => exact empty_test i j k sx sy px py (by omega) hk
    | succ s ih =>
      rw [List.replicate_succ, test_s, Int.zero_mul, Int.sub_zero,
        ih i (j+1) k (by omega) hk, ih (i+1) j (k-1) (by omega) (by omega),
        coeff_s, coeff_s, show k-1+2 = k+2-1 by omega]
      simp only [Int.mul_add]
      omega
  | succ d ih =>
    rw [List.replicate_succ, test_d, Int.zero_mul, Int.sub_zero,
      ih i (j+1) k (by omega) hk, ih (i+1) j (k-1) (by omega) (by omega),
      coeff_d, coeff_d, show k-1+2 = k+2-1 by omega]
    simp only [Int.mul_add, Int.mul_sub]
    omega

private theorem replicate_E (n m : Nat) (pos : 0 < m) :
    E (List.replicate n 0) m = 0 := by
  induction n with
  | zero => exact E_hi _ m pos
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [List.replicate_succ, E, Int.zero_mul, Int.sub_zero]; exact ih

private theorem centre_low {zs : List Int} (hz : zs.sum = 0) :
    ∀ m, m < 2 → E zs m = E (List.replicate zs.length 0) m := by
  intro m hm
  rcases (show m = 0 ∨ m = 1 by omega) with h|h
  · rw [h, E_zero, E_zero]
  · rw [h, replicate_E _ 1 (by decide), E_one, hz, Int.neg_zero]

/-- The general relation at order two for signed, centred coordinates.
The two label lists need not have equal lengths or be distinct. -/
theorem centred_energy {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ds ss) (px : 0 < xs.length) (py : 0 < ys.length)
    (sx : xs.sum = 0) (sy : ys.sum = 0) (sd : ds.sum = 0) (st : ss.sum = 0)
    (i j : Nat) (k : Int)
    (h : ds.length + ss.length + i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    Even.sq xs * coeff ds.length ss.length (k+2) + Even.sq ys * coeff ds.length ss.length k =
      Even.sq ds * coeff (ds.length-2) ss.length k +
      Even.sq ss * coeff ds.length (ss.length-2) k := by
  have d := difference_labels (ss := ss) (i := i) (j := j)
    (List.length_replicate.symm) px py (centre_low sd) (by omega)
  have s := sum_labels (ds := List.replicate ds.length 0) (i := i) (j := j)
    (List.length_replicate.symm) px py (centre_low st) (by rw [List.length_replicate]; omega)
  have eq : (xs.length:Int)-1-i = k := by omega
  rw [test_zero cov, replicate_E _ 2 (by decide), Int.sub_zero, eq] at d
  rw [homogeneous_second _ _ _ _ k sx sy px py h hk, List.length_replicate,
    replicate_E _ 2 (by decide), Int.sub_zero, eq] at s
  have e : E xs 2 * coeff ds.length ss.length (k+2) + E ys 2 * coeff ds.length ss.length k =
      E ds 2 * coeff (ds.length-2) ss.length k + E ss 2 * coeff ds.length (ss.length-2) k := by
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
    conv =>
      rhs
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc (wt xs * wt ys) (E ss 2)]
    omega
  have q := congrArg (fun x : Int => 2 * x) e
  simp only [Int.mul_add, ← Int.mul_assoc 2, twice_E_two, sx, sy, sd, st, Int.zero_mul,
    Int.zero_sub, Int.neg_mul] at q
  omega

/-- Identity (F) with denominators cleared. Each list is centred at zero.
Both label lists may be different, so their squared sums enter separately. -/
theorem wide_energy {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ds ss) (lx : xs.length = 40) (ly : ys.length = 38)
    (ld : ds.length = 38) (ls : ss.length = 38) (sx : xs.sum = 0) (sy : ys.sum = 0)
    (sd : ds.sum = 0) (st : ss.sum = 0) :
    37 * (19 * Even.sq xs - 20 * Even.sq ys) = 10 * (Even.sq ds + Even.sq ss) := by
  have q := centred_energy nx ny cov (by omega) (by omega) sx sy sd st 1 1 38
    (by omega) (by omega)
  rw [ld, ls, show coeff 38 38 (38+2) = 33578000610 by decide +kernel,
    show coeff 38 38 38 = -35345263800 by decide +kernel,
    show coeff (38-2) 38 38 = 477638700 by decide +kernel,
    show coeff 38 (38-2) 38 = 477638700 by decide +kernel] at q
  omega

/-- The corresponding identity for a centred 20 by 18 rectangle. -/
theorem wide_energy20 {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ds ss) (lx : xs.length = 20) (ly : ys.length = 18)
    (ld : ds.length = 18) (ls : ss.length = 18) (sx : xs.sum = 0) (sy : ys.sum = 0)
    (sd : ds.sum = 0) (st : ss.sum = 0) :
    17 * (9 * Even.sq xs - 10 * Even.sq ys) = 5 * (Even.sq ds + Even.sq ss) := by
  have q := centred_energy nx ny cov (by omega) (by omega) sx sy sd st 1 1 18
    (by omega) (by omega)
  rw [ld, ls, show coeff 18 18 (18+2) = 43758 by decide +kernel,
    show coeff 18 18 18 = -48620 by decide +kernel,
    show coeff (18-2) 18 18 = 1430 by decide +kernel,
    show coeff 18 (18-2) 18 = 1430 by decide +kernel] at q
  omega

end Queen75.ZI
