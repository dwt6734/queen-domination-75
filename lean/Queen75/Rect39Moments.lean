import Queen75.Rect39Reflect
import Queen75.HighCoeff
import Queen75.IntRing

/-!
# Coefficients for the vacant-origin subcase

Use the coefficient at horizontal degree 18 for either 19 or 20
columns against 19 rows.  The same two identities then apply to
both colours.  For the joined rectangle use degree 38. In each
case the powers of the column variables enter only through
the second moment plus the square of the first moment.
-/
namespace Queen75.Rect39
open Queen75.ZI Queen75.Unpaired Queen75.Even

def small2 (x s y d : Int) : Int :=
  19*x - 20*d^2 + 40*d*s - 19*s^2 - 19*y

def small3 (x s y w d h u : Int) : Int :=
  -918*x*d + 969*x*s + 320*d^3 - 1020*d^2*s + 60*d*h + 1020*d*s^2
    + 1020*d*y - 323*s^3 - 969*s*y - 380*u - 646*w

def joined2 (x s y d h : Int) : Int :=
  703*x - 720*d^2 + 1480*d*s - 20*h - 740*s^2 - 740*y

def joined3 (x s y w d h u : Int) : Int :=
  -1998*x*d + 2109*x*s + 680*d^3 - 2160*d^2*s + 120*d*h + 2220*d*s^2
   + 2220*d*y - 60*h*s - 740*s^3 - 2220*s*y - 800*u - 1480*w

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem small2_zero {xs ys ds : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ds)
    (lx : 19 ≤ xs.length ∧ xs.length ≤ 20)
    (ly : ys.length = 19) (ld : ds.length = 19) :
    small2 (sq xs + xs.sum^2) ys.sum (sq ys) ds.sum = 0 := by
  have e := W_zero (k := 18) (r := 2) nx ny c (by omega) (by omega) (by decide)
    ld (by decide) (xs.length-19) 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),
    Int.add_zero,Int.zero_add] at e
  simp only [k19_19_18,k19_19_19,k19_19_20,k19_18_18,k19_18_19,k19_17_18,k18_19_18,k18_19_19,k18_18_18,k17_19_18,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at e
  unfold small2
  apply Int.eq_of_mul_eq_mul_left (show (806547456:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← e]
  int_ring

theorem small3_zero {xs ys ds : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ds)
    (lx : 19 ≤ xs.length ∧ xs.length ≤ 20)
    (ly : ys.length = 19) (ld : ds.length = 19) :
    small3 (sq xs + xs.sum^2) ys.sum (sq ys) (cube ys) ds.sum (sq ds) (cube ds) = 0 := by
  have e := W_zero (k := 18) (r := 3) nx ny c (by omega) (by omega) (by decide)
    ld (by decide) (xs.length-19) 1 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),
    Int.add_zero,Int.zero_add] at e
  simp only [k19_19_18,k19_19_19,k19_19_20,k19_19_21,k19_18_18,k19_18_19,k19_18_20,k19_17_18,k19_17_19,k19_16_18,k18_19_18,k18_19_19,k18_19_20,k18_18_18,k18_18_19,k18_17_18,k17_19_18,k17_19_19,k17_18_18,k16_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at e
  unfold small3
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← e]
  int_ring

theorem joined2_zero {xs ys ds : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ds)
    (lx : xs.length = 39)
    (ly : ys.length = 37) (ld : ds.length = 38) :
    joined2 (sq xs + xs.sum^2) ys.sum (sq ys) ds.sum (sq ds) = 0 := by
  have e := W_zero (k := 38) (r := 2) nx ny c (by omega) (by omega) (by decide)
    ld (by decide) 0 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),
    Int.add_zero,Int.zero_add] at e
  simp only [k38_38_38,k38_38_39,k38_38_40,k38_37_38,k38_37_39,k38_36_38,k37_38_38,k37_38_39,k37_37_38,k36_38_38,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at e
  unfold joined2
  apply Int.eq_of_mul_eq_mul_left (show (7923452866560:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← e]
  int_ring

theorem joined3_zero {xs ys ds : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ds)
    (lx : xs.length = 39)
    (ly : ys.length = 37) (ld : ds.length = 38) :
    joined3 (sq xs + xs.sum^2) ys.sum (sq ys) (cube ys) ds.sum (sq ds) (cube ds) = 0 := by
  have e := W_zero (k := 38) (r := 3) nx ny c (by omega) (by omega) (by decide)
    ld (by decide) 0 1 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),
    Int.add_zero,Int.zero_add] at e
  simp only [k38_38_38,k38_38_39,k38_38_40,k38_38_41,k38_37_38,k38_37_39,k38_37_40,k38_36_38,k38_36_39,k38_35_38,k37_38_38,k37_38_39,k37_38_40,k37_37_38,k37_37_39,k37_36_38,k36_38_38,k36_38_39,k36_37_38,k35_38_38,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at e
  unfold joined3
  apply Int.eq_of_mul_eq_mul_left (show (2641150955520:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← e]
  int_ring

end Queen75.Rect39

