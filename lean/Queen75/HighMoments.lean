import Queen75.HighPolys
import Queen75.HighCoeff
import Queen75.IntRing

/-!
# Interpolation equations of orders three and four

The variables x,X are the second and fourth column power sums.
The four row sums are a,A,y,Y and the four common label sums
are c,C,l,L, in increasing order of degree. The odd column sums
are zero. The integer coefficients are checked against the signed
binomial convolution in Unpaired.coeff.
-/
namespace Queen75.ZI
open Queen75.Unpaired Queen75.Even
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem B3_zero {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 20) (ly : ys.length = 19) (ll : ls.length = 19)
    (sx : xs.sum = 0) (cx : cube xs = 0) :
    B3 (sq xs) (fourth xs) ys.sum (sq ys) (cube ys) (fourth ys)
      ls.sum (sq ls) (cube ls) (fourth ls) = 0 := by
  have h := W_zero (k := 18) (r := 3) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 1 1 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k16_19_18,k17_18_18,k17_19_18,k17_19_19,k18_17_18,k18_18_18,k18_18_19,k18_19_18,k18_19_19,k18_19_20,k19_16_18,k19_17_18,k19_17_19,k19_18_18,k19_18_19,k19_18_20,k19_19_18,k19_19_19,k19_19_20,k19_19_21,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,sx,cx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  unfold B3
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem B4_zero {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 20) (ly : ys.length = 19) (ll : ls.length = 19)
    (sx : xs.sum = 0) (cx : cube xs = 0) :
    B4 (sq xs) (fourth xs) ys.sum (sq ys) (cube ys) (fourth ys)
      ls.sum (sq ls) (cube ls) (fourth ls) = 0 := by
  have h := W_zero (k := 16) (r := 4) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 3 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k15_19_16,k16_18_16,k16_19_16,k16_19_17,k17_17_16,k17_18_16,k17_18_17,k17_19_16,k17_19_17,k17_19_18,k18_16_16,k18_17_16,k18_17_17,k18_18_16,k18_18_17,k18_18_18,k18_19_16,k18_19_17,k18_19_18,k18_19_19,k19_15_16,k19_16_16,k19_16_17,k19_17_16,k19_17_17,k19_17_18,k19_18_16,k19_18_17,k19_18_18,k19_18_19,k19_19_16,k19_19_17,k19_19_18,k19_19_19,k19_19_20,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,sx,cx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  unfold B4
  apply Int.eq_of_mul_eq_mul_left (show (1078272:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem B4r_zero {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 20) (ly : ys.length = 19) (ll : ls.length = 19)
    (sx : xs.sum = 0) (cx : cube xs = 0) :
    B4r (sq xs) (fourth xs) ys.sum (sq ys) (cube ys) (fourth ys)
      ls.sum (sq ls) (cube ls) (fourth ls) = 0 := by
  have h := W_zero (k := 18) (r := 4) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 1 2 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k15_19_18,k16_18_18,k16_19_18,k16_19_19,k17_17_18,k17_18_18,k17_18_19,k17_19_18,k17_19_19,k17_19_20,k18_16_18,k18_17_18,k18_17_19,k18_18_18,k18_18_19,k18_18_20,k18_19_18,k18_19_19,k18_19_20,k18_19_21,k19_15_18,k19_16_18,k19_16_19,k19_17_18,k19_17_19,k19_17_20,k19_18_18,k19_18_19,k19_18_20,k19_18_21,k19_19_18,k19_19_19,k19_19_20,k19_19_21,k19_19_22,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,sx,cx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  unfold B4r
  apply Int.eq_of_mul_eq_mul_left (show (359424:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem G4_zero {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 40) (ly : ys.length = 38) (ll : ls.length = 38)
    (sx : xs.sum = 0) (cx : cube xs = 0) :
    G4 (sq xs) (fourth xs) ys.sum (sq ys) (cube ys) (fourth ys)
      ls.sum (sq ls) (cube ls) (fourth ls) = 0 := by
  have h := W_zero (k := 36) (r := 4) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 3 1 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k34_38_36,k35_37_36,k35_38_36,k35_38_37,k36_36_36,k36_37_36,k36_37_37,k36_38_36,k36_38_37,k36_38_38,k37_35_36,k37_36_36,k37_36_37,k37_37_36,k37_37_37,k37_37_38,k37_38_36,k37_38_37,k37_38_38,k37_38_39,k38_34_36,k38_35_36,k38_35_37,k38_36_36,k38_36_37,k38_36_38,k38_37_36,k38_37_37,k38_37_38,k38_37_39,k38_38_36,k38_38_37,k38_38_38,k38_38_39,k38_38_40,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,sx,cx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  unfold G4
  apply Int.eq_of_mul_eq_mul_left (show (94326819840:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem G4r_zero {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 40) (ly : ys.length = 38) (ll : ls.length = 38)
    (sx : xs.sum = 0) (cx : cube xs = 0) :
    G4r (sq xs) (fourth xs) ys.sum (sq ys) (cube ys) (fourth ys)
      ls.sum (sq ls) (cube ls) (fourth ls) = 0 := by
  have h := W_zero (k := 38) (r := 4) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 1 3 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k34_38_38,k35_37_38,k35_38_38,k35_38_39,k36_36_38,k36_37_38,k36_37_39,k36_38_38,k36_38_39,k36_38_40,k37_35_38,k37_36_38,k37_36_39,k37_37_38,k37_37_39,k37_37_40,k37_38_38,k37_38_39,k37_38_40,k37_38_41,k38_34_38,k38_35_38,k38_35_39,k38_36_38,k38_36_39,k38_36_40,k38_37_38,k38_37_39,k38_37_40,k38_37_41,k38_38_38,k38_38_39,k38_38_40,k38_38_41,k38_38_42,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,sx,cx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  unfold G4r
  apply Int.eq_of_mul_eq_mul_left (show (188653639680:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

end Queen75.ZI
