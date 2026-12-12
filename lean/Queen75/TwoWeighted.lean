import Queen75.Homogeneous
import Queen75.Expansion

/-!
# A two-list grid test in terms of elementary and complete functions

Scale each coefficient by 24, so Newton's identities up to order four
will use integer coefficients alone. The interpolation identity itself
works at every order.
-/
namespace Queen75.ZI
open Queen75.Unpaired

def TwoW (xs ys ls ms : List Int) (n b r : Nat) (k : Int) :=
  ((List.range (r+1)).map fun m => (24 * E ls m) *
    ((List.range (r-m+1)).map fun p => (24 * E ms p) *
      ((List.range (r-m-p+1)).map fun u => (24 * H xs u) * (24 * H ys (r-m-p-u)) *
        coeff (n-m) (b-p) (k+u)).sum).sum).sum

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
theorem TwoW_eval {xs ys ls ms : List Int} {n b r i j : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length) (hn : ls.length = n) (hb : ms.length = b)
    (deg : n+b+i+j+2 = xs.length+ys.length+r)
    (hk : k+i+1 = (xs.length:Int)) :
    wt xs * wt ys * TwoW xs ys ls ms n b r k = (24*24*24*24) * test xs ys ls ms i j := by
  subst n b
  rw [test_expand deg, TwoW]
  apply scale
  intro m hm
  have lm := List.mem_range.mp hm
  by_cases large : ls.length < m
  · simp only [E_hi ls m large,Int.mul_zero,Int.zero_mul]
  rw [← Int.mul_assoc, ← Int.mul_assoc (24*24*24*24)]
  apply scale
  intro p hp
  have lp := List.mem_range.mp hp
  by_cases big : ms.length < p
  · simp only [E_hi ms p big,Int.mul_zero,Int.zero_mul]
  rw [test_homogeneous_all (k := k) (r := r-m-p) px py (by omega) hk,
    ← Int.mul_assoc, ← Int.mul_assoc (24*24*24*24 * E ls m), ← Int.mul_assoc
      (24*24*24*24 * E ls m * E ms p)]
  apply scale
  intro u _
  ac_rfl

theorem TwoW_zero {xs ys ls ms : List Int} {n b r : Nat} {k : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ls ms)
    (px : 0 < xs.length) (py : 0 < ys.length) (_hr : r ≤ 4)
    (hn : ls.length=n) (hb : ms.length=b) (_h : r≤n) (i j : Nat)
    (deg : n+b+i+j+2=xs.length+ys.length+r)
    (hk : k+i+1=(xs.length:Int)) : TwoW xs ys ls ms n b r k = 0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
  rw [TwoW_eval px py hn hb deg hk,test_zero c,Int.mul_zero,Int.mul_zero]

end Queen75.ZI
