import Queen75.WideEnergy

/-!
# Rectangles with one more column than row (II.6)

A vertical translation can make the label sum zero, but need not
make the row sum zero. The quadratic term on the row axis must retain
the contribution from its first moment.
-/
namespace Queen75.ZI
open Queen75.Unpaired

private theorem empty_shifted {xs ys : List Int} (i j : Nat) (k : Int)
    (sx : xs.sum = 0)
    (px : 0 < xs.length) (py : 0 < ys.length)
    (h : i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys [] [] i j =
      -(wt xs * wt ys * (E xs 2 * coeff 0 0 (k+2) + (E ys 2 - ys.sum * ys.sum) * coeff 0 0 k)) := by
  rw [test_nil, coeff_zero, coeff_zero]
  by_cases x : k + 2 = 0
  · rw [if_pos x, if_neg (show k ≠ 0 by omega), ev_second (by omega) px,
      ev_top (xs := ys) (by omega), sx]
    simp only [Int.zero_mul, Int.zero_sub, Int.mul_one, Int.mul_zero, Int.add_zero,
      Int.mul_neg, Int.neg_mul]
    rw [Int.mul_right_comm]
  rw [if_neg x]
  by_cases y : k = 0
  · rw [if_pos y, ev_top (xs := xs) (by omega), ev_second (by omega) py, ← Int.neg_sub (E ys 2) (ys.sum * ys.sum)]
    simp only [Int.zero_mul, Int.zero_sub, Int.mul_one, Int.mul_zero, Int.zero_add,
      Int.mul_neg, Int.mul_assoc]
  rw [if_neg y]
  simp only [Int.mul_zero, Int.add_zero, Int.neg_zero]
  rcases (show i+1 < xs.length ∨ j+1 < ys.length ∨ i = xs.length by omega) with lt|lt|mid
  · rw [ev_low lt, Int.zero_mul]
  · rw [ev_low lt, Int.mul_zero]
  · rw [ev_next mid px, sx, Int.mul_zero, Int.zero_mul]

/-- For a homogeneous product the terms two degrees above the threshold
come only from the two axis polynomials. The column sum kills the mixed term. -/
private theorem homogeneous_shifted {xs ys : List Int} (d s i j : Nat) (k : Int)
    (sx : xs.sum = 0)
    (px : 0 < xs.length) (py : 0 < ys.length)
    (h : d + s + i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys (List.replicate d 0) (List.replicate s 0) i j =
      -(wt xs * wt ys * (E xs 2 * coeff d s (k+2) + (E ys 2 - ys.sum * ys.sum) * coeff d s k)) := by
  induction d generalizing i j k with
  | zero =>
    induction s generalizing i j k with
    | zero => exact empty_shifted i j k sx px py (by omega) hk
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

private theorem zero_higher (n m : Nat) (pos : 0 < m) :
    E (List.replicate n 0) m = 0 := by
  induction n with
  | zero => exact E_hi _ m pos
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [List.replicate_succ, E, Int.zero_mul, Int.sub_zero]; exact ih

private theorem zero_first {zs : List Int} (hz : zs.sum = 0) :
    ∀ m, m < 2 → E zs m = E (List.replicate zs.length 0) m := by
  intro m hm
  rcases (show m = 0 ∨ m = 1 by omega) with h|h
  · rw [h, E_zero, E_zero]
  · rw [h, zero_higher _ 1 (by decide), E_one, hz, Int.neg_zero]

/-- The general relation at order two for centred columns and labels.
The two label lists need not have equal lengths or be distinct. -/
theorem shifted_energy {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ds ss) (px : 0 < xs.length) (py : 0 < ys.length)
    (sx : xs.sum = 0) (sd : ds.sum = 0) (st : ss.sum = 0)
    (i j : Nat) (k : Int)
    (h : ds.length + ss.length + i + j = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    Even.sq xs * coeff ds.length ss.length (k+2) + (Even.sq ys + ys.sum * ys.sum) * coeff ds.length ss.length k =
      Even.sq ds * coeff (ds.length-2) ss.length k +
      Even.sq ss * coeff ds.length (ss.length-2) k := by
  have d := difference_labels (ss := ss) (i := i) (j := j)
    (List.length_replicate.symm) px py (zero_first sd) (by omega)
  have s := sum_labels (ds := List.replicate ds.length 0) (i := i) (j := j)
    (List.length_replicate.symm) px py (zero_first st) (by rw [List.length_replicate]; omega)
  have eq : (xs.length:Int)-1-i = k := by omega
  rw [test_zero cov, zero_higher _ 2 (by decide), Int.sub_zero, eq] at d
  rw [homogeneous_shifted _ _ _ _ k sx px py h hk, List.length_replicate,
    zero_higher _ 2 (by decide), Int.sub_zero, eq] at s
  have e : E xs 2 * coeff ds.length ss.length (k+2) + (E ys 2 - ys.sum * ys.sum) * coeff ds.length ss.length k =
      E ds 2 * coeff (ds.length-2) ss.length k + E ss 2 * coeff ds.length (ss.length-2) k := by
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
    conv =>
      rhs
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc (wt xs * wt ys) (E ss 2)]
    omega
  have yy : 2 * (E ys 2 - ys.sum * ys.sum) = -(Even.sq ys + ys.sum * ys.sum) := by
    have := twice_E_two ys
    omega
  have q := congrArg (fun x : Int => 2 * x) e
  simp only [Int.mul_add, ← Int.mul_assoc 2, twice_E_two, yy, sx, sd, st, Int.zero_mul,
    Int.zero_sub, Int.neg_mul] at q
  omega

private theorem odd_centred {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ls ls) (lx : xs.length = 20) (ly : ys.length = 19)
    (ll : ls.length = 19) (sx : xs.sum = 0) (sl : ls.sum = 0) :
    Even.sq xs = Even.sq ys + ys.sum * ys.sum := by
  have q := shifted_energy nx ny cov (by omega) (by omega) sx sl sl 1 0 18
    (by omega) (by omega)
  rw [ll, show coeff 19 19 (18+2) = 92378 by decide +kernel,
    show coeff 19 19 18 = -92378 by decide +kernel,
    show coeff (19-2) 19 18 = 0 by decide +kernel,
    show coeff 19 (19-2) 18 = 0 by decide +kernel] at q
  omega

private def stretch (a : Int) (xs : List Int) := xs.map fun x => 19*x-a

private theorem stretch_nd {xs : List Int} (nd : xs.Nodup) (a : Int) :
    (stretch a xs).Nodup := by
  rw [stretch, List.Nodup, List.pairwise_map]
  exact nd.imp (by intro x y ne he; apply ne; omega)

private theorem stretch_sum (xs : List Int) (a : Int) :
    (stretch a xs).sum = 19*xs.sum - (xs.length:Int)*a := by
  induction xs with
  | nil => simp [stretch]
  | cons x xs ih =>
    change (19*x-a) + (stretch a xs).sum = _
    rw [ih, List.sum_cons, List.length_cons, Int.ofNat_succ, Int.add_mul, Int.one_mul]
    omega

private theorem stretch_sq (xs : List Int) (a : Int) :
    Even.sq (stretch a xs) = 361*Even.sq xs - 38*(a*xs.sum) + (xs.length:Int)*(a*a) := by
  induction xs with
  | nil => simp [stretch, Even.sq]
  | cons x xs ih =>
    change (19*x-a)*(19*x-a) + Even.sq (stretch a xs) =
      361*(x*x + Even.sq xs) - 38*(a*(x+xs.sum)) + ((x::xs).length:Int)*(a*a)
    rw [ih, List.length_cons, Int.ofNat_succ]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul,
      Int.mul_assoc, Int.mul_left_comm x 19, Int.mul_comm x a, Int.mul_left_comm a 19]
    omega

private theorem stretch_cover {xs ys ls : List Int} (cov : Cover xs ys ls ls) (a : Int) :
    Cover (stretch 0 xs) (stretch a ys) (stretch a ls) (stretch a ls) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  rcases cov i hi j hj with d|s
  · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,s,by omega⟩)

/-- Equation (9) in II.6. Scale by 19 and translate vertically by the
sum of the original labels, so that the transformed labels sum to zero. -/
theorem odd_energy {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ls ls) (lx : xs.length = 20) (ly : ys.length = 19)
    (ll : ls.length = 19) (sx : xs.sum = 0) :
    19 * Even.sq xs = 19 * Even.sq ys - ys.sum * ys.sum +
      20 * ((ls.sum - ys.sum) * (ls.sum - ys.sum)) := by
  have z := odd_centred (stretch_nd nx _) (stretch_nd ny _) (stretch_cover cov ls.sum)
    (by simp [stretch,lx]) (by simp [stretch,ly]) (by simp [stretch,ll])
    (by rw [stretch_sum,sx]; simp) (by rw [stretch_sum,ll]; omega)
  rw [stretch_sq, stretch_sq, stretch_sum, ly, sx] at z
  simp only [show ((19:Nat):Int) = 19 by rfl, Int.zero_mul, Int.mul_zero, Int.sub_mul,
    Int.mul_sub, Int.mul_assoc, Int.mul_left_comm ls.sum 19, Int.mul_left_comm ys.sum 19,
    Int.mul_comm ys.sum ls.sum] at z ⊢
  omega


/-- Equation (10) in II.6 with denominators cleared. In the present
coordinates the missing row that makes the row sum zero is -ys.sum.
It is added only to the square sum and is never assumed to be covered. -/
theorem extra_row {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ls ls) (lx : xs.length = 40) (ly : ys.length = 37)
    (ll : ls.length = 38) (sx : xs.sum = 0) (sl : ls.sum = 0) :
    703 * Even.sq xs = 740 * Even.sq ((-ys.sum)::ys) + 20 * Even.sq ls := by
  have q := shifted_energy nx ny cov (by omega) (by omega) sx sl sl 1 0 38
    (by omega) (by omega)
  rw [ll, show coeff 38 38 (38+2) = 33578000610 by decide +kernel,
    show coeff 38 38 38 = -35345263800 by decide +kernel,
    show coeff (38-2) 38 38 = 477638700 by decide +kernel,
    show coeff 38 (38-2) 38 = 477638700 by decide +kernel] at q
  rw [show Even.sq ((-ys.sum)::ys) = (-ys.sum)*(-ys.sum)+Even.sq ys by rfl,
    Int.neg_mul_neg]
  omega

end Queen75.ZI
