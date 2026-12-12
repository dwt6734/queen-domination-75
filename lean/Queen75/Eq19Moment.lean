import Queen75.HighMoments
import Queen75.Eq19Profile
import Queen75.Expansion

/-!
# A general grid test in terms of elementary and complete functions

Scale each coefficient by 24, so Newton's identities up to order four
will use integer coefficients alone. The interpolation identity itself
works at every order.
-/
namespace Queen75.Eq19
open Queen75.Unpaired Queen75.ZI

def GeneralTest (xs ys ds ss : List Int) (n r : Nat) (k : Int) :=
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
theorem GeneralTest_eval {xs ys ds ss : List Int} {n r i j : Nat} {k : Int}
    (px : 0 < xs.length) (py : 0 < ys.length) (hn : ds.length = n) (hs : ss.length = n)
    (deg : n+n+i+j+2 = xs.length+ys.length+r)
    (hk : k+i+1 = (xs.length:Int)) :
    wt xs * wt ys * GeneralTest xs ys ds ss n r k = (24*24*24*24) * test xs ys ds ss i j := by
  subst n
  rw [test_expand (r:=r) (by omega), GeneralTest, hs]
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
  rw [hs] at big
  rw [test_homogeneous_all (k := k) (r := r-m-p) px py (by omega) hk,
    ← Int.mul_assoc, ← Int.mul_assoc (24*24*24*24 * E ds m), ← Int.mul_assoc
      (24*24*24*24 * E ds m * E ss p)]
  apply scale
  intro u _
  ac_rfl

theorem GeneralTest_zero {xs ys ds ss : List Int} {n r : Nat} {k : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ss)
    (px : 0 < xs.length) (py : 0 < ys.length) (_hr : r ≤ 4)
    (hn : ds.length=n) (hs : ss.length=n) (_h : r≤n) (i j : Nat)
    (deg : n+n+i+j+2=xs.length+ys.length+r)
    (hk : k+i+1=(xs.length:Int)) : GeneralTest xs ys ds ss n r k = 0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
  rw [GeneralTest_eval px py hn hs deg hk,test_zero c,Int.mul_zero,Int.mul_zero]


set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open Even

theorem energy {xs ys ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ss)
    (lx : xs.length=19) (ly : ys.length=19) (ld : ds.length=19) (ls : ss.length=19) :
    19 * (sq xs + xs.sum^2 - sq ys - ys.sum^2) +
      20 * ((xs.sum+ys.sum)*ds.sum - (xs.sum-ys.sum)*ss.sum - ds.sum*ss.sum) = 0 := by
  have h := GeneralTest_zero (k:=18) (r:=2) nx ny c (by omega) (by omega)
    (by decide) ld ls (by decide) 0 0 (by omega) (by omega)
  simp only [GeneralTest,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k17_19_18,k18_18_18,k18_19_18,k18_19_19,k19_17_18,k19_18_18,k19_18_19,
    k19_19_18,k19_19_19,k19_19_20,E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  apply Int.eq_of_mul_eq_mul_left (show (806547456:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Match.energy {xs ys : List Int} {d e : Int} (m : Match xs ys d e) :
    sq xs + d^2 = sq ys + e^2 := by
  have h := perm_sum (m.equal.map (fun z : Int => z*z))
  simp only [List.map_cons,List.sum_cons] at h
  unfold sq
  rw [show d^2 = d*d by int_ring,show e^2 = e*e by int_ring]
  omega

theorem Match.factor {xs ys ds ss : List Int} {d e : Int} (m : Match xs ys d e)
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ss)
    (lx : xs.length=19) (ly : ys.length=19) (ld : ds.length=19) (ls : ss.length=19) :
    (ds.sum + e - d) * (ss.sum + e + d) = e^2 - d^2 := by
  have h := Eq19.energy nx ny c lx ly ld ls
  rw [m.sums.1,m.sums.2] at h
  have u : sq xs + (-d)^2 - sq ys - (-e)^2 = 0 := by
    rw [show (-d)^2 = d^2 by int_ring,show (-e)^2 = e^2 by int_ring]
    have := m.energy
    omega
  rw [u] at h
  apply Int.eq_of_mul_eq_mul_left (show (20:Int) ≠ 0 by decide)
  calc
    _ = 20*(e^2-d^2) - (19 * 0 + 20 * ((-d + -e)*ds.sum - (-d - -e)*ss.sum -
      ds.sum*ss.sum)) := by int_ring
    _ = _ := by rw [h,Int.sub_zero]

end Queen75.Eq19
