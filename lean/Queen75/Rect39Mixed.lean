import Queen75.HighCoeff
import Queen75.IntRing

/-!
# The interpolation functional for two distinct diagonal lists

Generalize the symmetric W of Weighted to accept arbitrary lists of
the same length. This is used for the second colour and the full grid.
-/
namespace Queen75.Rect39
open Queen75.ZI Queen75.Unpaired

def mixed (xs ys ds ss : List Int) (n r : Nat) (k : Int) :=
  ((List.range (r+1)).map fun m => (24 * E ds m) *
    ((List.range (r-m+1)).map fun p => (24 * E ss p) *
      ((List.range (r-m-p+1)).map fun u => (24 * H xs u) * (24 * H ys (r-m-p-u)) *
        coeff (n-m) (n-p) (k+u)).sum).sum).sum

private theorem scale {a b : Int} {l : List Nat} {f g : Nat → Int}
    (eq : ∀ m ∈ l, a * f m = b * g m) :
    a * (l.map f).sum = b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      Int.mul_add, Int.mul_add, eq m (by simp), ih (fun x hx =>
        eq x (List.mem_cons_of_mem _ hx))]

/-- Two applications of linearity for the label lists, followed by
a convolution for the two coordinate lists. -/
theorem mixed_eval {xs ys ds ss : List Int} {n r i j : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length) (hd : ds.length = n) (hs : ss.length = n)
    (deg : n+n+i+j+2 = xs.length+ys.length+r)
    (hk : k+i+1 = (xs.length:Int)) :
    wt xs * wt ys * mixed xs ys ds ss n r k = (24*24*24*24) * test xs ys ds ss i j := by
  subst n
  rw [test_expand (r:=r) (by omega), mixed]
  apply scale
  intro m hm
  have lm := List.mem_range.mp hm
  by_cases large : ds.length < m
  · simp only [E_hi ds m large,Int.mul_zero,Int.zero_mul]
  rw [← Int.mul_assoc, ← Int.mul_assoc (24*24*24*24)]
  apply scale
  intro p hp
  have lp := List.mem_range.mp hp
  by_cases big : ss.length < p
  · simp only [E_hi ss p big,Int.mul_zero,Int.zero_mul]
  rw [test_homogeneous_all (k := k) (r := r-m-p) px py (by omega) hk,
    ← Int.mul_assoc, ← Int.mul_assoc (24*24*24*24 * E ds m), ← Int.mul_assoc
      (24*24*24*24 * E ds m * E ss p)]
  rw [hs]
  apply scale
  intro u _
  ac_rfl

theorem mixed_zero {xs ys ds ss : List Int} {n r : Nat} {k : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ss)
    (px : 0 < xs.length) (py : 0 < ys.length) (_hr : r ≤ 4)
    (hd : ds.length=n) (hs : ss.length=n) (_h : r≤n) (i j : Nat)
    (deg : n+n+i+j+2=xs.length+ys.length+r)
    (hk : k+i+1=(xs.length:Int)) : mixed xs ys ds ss n r k = 0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
  rw [mixed_eval px py hd hs deg hk,test_zero c,Int.mul_zero,Int.mul_zero]

end Queen75.Rect39
