import Queen75.Roots
import Queen75.ZInterp
import Queen75.ZGrid
import Queen75.Unpaired

/-!
# Changes in one list of diagonal labels

Fix the two coordinate lists and one label list. The two interpolation
functionals are linear in the polynomial in the remaining label form.
For two such polynomials of degree n whose signed elementary symmetric
functions agree below order r, only their difference at order r
contributes when the total degree exceeds the interpolation order by r.
These identities allow repeated labels and do not require coverage.
-/
namespace Queen75.ZI

/-- Apply the two interpolation functionals to a variable polynomial
in the form z, with the other factors in a. -/
private def integrate (xs ys : List Int) (a z : Int → Int → Int)
    (p : Int → Int) : Int :=
  eval xs (fun x => eval ys (fun y => a x y * p (z x y)))

private theorem integrate_add (xs ys : List Int) (a z : Int → Int → Int)
    (p q : Int → Int) :
    integrate xs ys a z (fun t => p t + q t) =
      integrate xs ys a z p + integrate xs ys a z q := by
  simp only [integrate, Int.mul_add, ev_add]

private theorem integrate_mul (xs ys : List Int) (a z : Int → Int → Int)
    (c : Int) (p : Int → Int) :
    integrate xs ys a z (fun t => c * p t) = c * integrate xs ys a z p := by
  unfold integrate
  rw [← ev_mul]
  apply congrArg (eval xs)
  funext x
  rw [← ev_mul]
  apply congrArg (eval ys)
  funext y
  rw [Int.mul_left_comm]

/-- In the term of order m, the remaining n-m factors can be represented
as a list of zero labels, so the same degree bounds apply to each term. -/
private theorem integrate_prod (xs ys : List Int) (a z : Int → Int → Int)
    (ds : List Int) :
    integrate xs ys a z (prod ds) =
      ((List.range (ds.length+1)).map fun m =>
        E ds m * integrate xs ys a z (prod (List.replicate (ds.length-m) 0))).sum := by
  rw [funext (prod_expand ds)]
  generalize List.range (ds.length+1) = ms
  induction ms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simpa only [Int.zero_mul] using integrate_mul xs ys a z 0 (fun _ => 1)
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integrate_add, integrate_mul, ih, funext (prod_replicate_zero (ds.length-m))]

private theorem last_term (n : Nat) (f : Nat → Int) :
    ((List.range (n+1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ]
  generalize List.range n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, List.map_cons, List.sum_cons, ih, List.map_cons,
      List.sum_cons, Int.add_assoc]

private theorem isolate {n r : Nat} (f g : Nat → Int) (hr : r ≤ n)
    (equal : ∀ m, m ≤ n → m ≠ r → f m = g m) :
    ((List.range (n+1)).map f).sum - ((List.range (n+1)).map g).sum = f r - g r := by
  induction n with
  | zero =>
    have h : r = 0 := by omega
    subst r
    rw [last_term, last_term]
    simp
  | succ n ih =>
    rw [last_term, last_term (n+1) g]
    by_cases last : r = n+1
    · have h : (List.range (n+1)).map f = (List.range (n+1)).map g := by
        apply List.map_congr_left
        intro m hm
        have mi := List.mem_range.mp hm
        exact equal m (by omega) (by omega)
      rw [last, h]
      omega
    · have prev := ih (by omega) (fun m hm => equal m (by omega))
      rw [equal (n+1) (Nat.le_refl _) (Ne.symm last)]
      omega

/-- A common reduction for the two slopes. All orders below r cancel
by equality of the coefficients. Higher orders are annihilated by the
degree bound, leaving a single monomial at the interpolation order. -/
private theorem variation (xs ys : List Int) (a z : Int → Int → Int)
    (T : List Int → Int) (ht : ∀ l, T l = integrate xs ys a z (prod l))
    {ds es : List Int} {r : Nat} {k : Int}
    (hl : ds.length = es.length) (low : ∀ m, m < r → E ds m = E es m)
    (small : ∀ n, n+r < ds.length → T (List.replicate n 0) = 0)
    (top : r ≤ ds.length → T (List.replicate (ds.length-r) 0) = wt xs * wt ys * k) :
    T ds - T es = wt xs * wt ys * (E ds r - E es r) * k := by
  have exp (l : List Int) :
      T l = ((List.range (l.length+1)).map fun m =>
        E l m * T (List.replicate (l.length-m) 0)).sum := by
    simp only [ht, integrate_prod xs ys a z l]
  rw [exp ds, exp es, ← hl]
  by_cases hr : r ≤ ds.length
  · rw [isolate _ _ hr]
    · rw [top hr, ← Int.sub_mul]
      ac_rfl
    · intro m hm ne
      by_cases lt : m < r
      · rw [low m lt]
      · rw [small (ds.length-m) (by omega), Int.mul_zero, Int.mul_zero]
  · rw [E_hi ds r (by omega), E_hi es r (by omega), Int.sub_self,
        Int.mul_zero, Int.zero_mul, Int.sub_eq_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    have mi := List.mem_range.mp hm
    rw [low m (by omega)]

/-- Variation of the difference labels, with all sum labels fixed. -/
theorem difference_labels {xs ys ds es ss : List Int} {r i j : Nat}
    (hl : ds.length = es.length) (px : 0 < xs.length) (py : 0 < ys.length)
    (low : ∀ m, m < r → E ds m = E es m)
    (deg : ds.length + ss.length + i + j + 2 = xs.length + ys.length + r) :
    test xs ys ds ss i j - test xs ys es ss i j =
      wt xs * wt ys * (E ds r - E es r) *
        Queen75.Unpaired.coeff (ds.length-r) ss.length ((xs.length : Int)-1-i) := by
  have d : ds.length + ss.length + i + j = (xs.length-1) + (ys.length-1) + r := by
    omega
  clear deg
  refine variation xs ys (fun x y => x^i * y^j * prod ss (y+x)) (fun x y => y-x)
    (fun l => test xs ys l ss i j) ?_ hl low ?_ ?_
  · intro l
    unfold test integrate
    apply congrArg (eval xs)
    funext x
    apply congrArg (eval ys)
    funext y
    dsimp only
    ac_rfl
  · intro n hn
    exact test_low xs ys (List.replicate n 0) ss i j
      (by rw [List.length_replicate]; omega)
  · intro hr
    have e := test_top xs ys (List.replicate (ds.length-r) 0) ss i j
      ((xs.length : Int)-1-i) (by rw [List.length_replicate]; omega) (by omega)
    rw [List.length_replicate] at e
    exact e

/-- Variation of the sum labels, with all difference labels fixed. -/
theorem sum_labels {xs ys ds ss es : List Int} {r i j : Nat}
    (hl : ss.length = es.length) (px : 0 < xs.length) (py : 0 < ys.length)
    (low : ∀ m, m < r → E ss m = E es m)
    (deg : ds.length + ss.length + i + j + 2 = xs.length + ys.length + r) :
    test xs ys ds ss i j - test xs ys ds es i j =
      wt xs * wt ys * (E ss r - E es r) *
        Queen75.Unpaired.coeff ds.length (ss.length-r) ((xs.length : Int)-1-i) := by
  have d : ds.length + ss.length + i + j = (xs.length-1) + (ys.length-1) + r := by
    omega
  clear deg
  refine variation xs ys (fun x y => x^i * y^j * prod ds (y-x)) (fun x y => y+x)
    (fun l => test xs ys ds l i j) (fun _ => rfl) hl low ?_ ?_
  · intro n hn
    exact test_low xs ys ds (List.replicate n 0) i j
      (by rw [List.length_replicate]; omega)
  · intro hr
    have e := test_top xs ys ds (List.replicate (ss.length-r) 0) i j
      ((xs.length : Int)-1-i) (by rw [List.length_replicate]; omega) (by omega)
    rw [List.length_replicate] at e
    exact e

/-- Reflecting the column coordinate interchanges the label lists.
The unaffected intermediate test cancels after the two variations. -/
theorem compare_swapped_labels {xs ys ds ss : List Int} {r i j : Nat}
    (hl : ds.length = ss.length) (px : 0 < xs.length) (py : 0 < ys.length)
    (low : ∀ m, m < r → E ds m = E ss m)
    (deg : ds.length + ss.length + i + j + 2 = xs.length + ys.length + r) :
    test xs ys ds ss i j - test xs ys ss ds i j =
      wt xs * wt ys * ((E ds r - E ss r) *
        (Queen75.Unpaired.coeff (ds.length-r) ds.length ((xs.length : Int)-1-i) -
         Queen75.Unpaired.coeff ds.length (ds.length-r) ((xs.length : Int)-1-i))) := by
  have hd := difference_labels (ss := ss) (i := i) (j := j) hl px py low deg
  have hs := sum_labels (ds := ss) (i := i) (j := j) hl px py low (by omega)
  rw [← hl] at hd hs
  calc
    _ = (test xs ys ds ss i j - test xs ys ss ss i j) -
        (test xs ys ss ds i j - test xs ys ss ss i j) := by omega
    _ = _ := by rw [hd, hs, ← Int.mul_sub, Int.mul_assoc (wt xs * wt ys)]

end Queen75.ZI
