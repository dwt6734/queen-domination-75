import Queen75.Rect39Series

/-!
# Coefficient equations

The two digits indicate the order and the horizontal multiplier
degree, respectively. Every coefficient is obtained by expanding
the vanishing grid functional in the kernel.
-/
namespace Queen75.Rect39
open Queen75.ZI
open Queen75.Even (sq)
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000

variable {X T Y R H J K : List Int}

def Series.XY41 (d : Series) : Int :=
  -3553*d.C^4 + 21318*d.C^2*d.X - 21318*d.C^2*d.Y + 16720*d.C*d.h + 28424*d.C*d.y + 660*d.H^2 +
    2244*d.H*d.X - 8721*d.X^2 + 21318*d.X*d.Y - 10659*d.Y^2 - 12540*d.h4 - 17442*d.x4 - 21318*d.y4

theorem Centred.XY41 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XY41 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 4) (n := 19) g.nx g.ny g.xy
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 1 2 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_19_22, k19_18_18, k19_18_19, k19_18_20, k19_18_21,
    k19_17_18, k19_17_19, k19_17_20, k19_16_18, k19_16_19, k19_15_18, k18_19_18, k18_19_19,
    k18_19_20, k18_19_21, k18_18_18, k18_18_19, k18_18_20, k18_17_18, k18_17_19, k18_16_18,
    k17_19_18, k17_19_19, k17_19_20, k17_18_18, k17_18_19, k17_17_18, k16_19_18, k16_19_19,
    k16_18_18, k15_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XY41,series]
  apply Int.eq_of_mul_eq_mul_left (show (359424:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.XY43 (d : Series) : Int :=
  969*d.C^4 - 748*d.C^2*d.H - 7106*d.C^2*d.X + 5814*d.C^2*d.Y - 4400*d.C*d.h - 7752*d.C*d.y -
    220*d.H^2 - 748*d.H*d.Y + 3553*d.X^2 - 7106*d.X*d.Y + 2907*d.Y^2 + 4180*d.h4 + 7106*d.x4 +
    5814*d.y4

theorem Centred.XY43 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XY43 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 16) (r := 4) (n := 19) g.nx g.ny g.xy
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 3 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_16, k19_19_17, k19_19_18, k19_19_19, k19_19_20, k19_18_16, k19_18_17, k19_18_18, k19_18_19,
    k19_17_16, k19_17_17, k19_17_18, k19_16_16, k19_16_17, k19_15_16, k18_19_16, k18_19_17,
    k18_19_18, k18_19_19, k18_18_16, k18_18_17, k18_18_18, k18_17_16, k18_17_17, k18_16_16,
    k17_19_16, k17_19_17, k17_19_18, k17_18_16, k17_18_17, k17_17_16, k16_19_16, k16_19_17,
    k16_18_16, k15_19_16,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XY43,series]
  apply Int.eq_of_mul_eq_mul_left (show (1078272:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.TR40 (d : Series) : Int :=
  -2907*d.A^4 + 2244*d.A^2*d.H + 21318*d.A^2*d.R - 17442*d.A^2*d.T - 23256*d.A*d.t + 660*d.H^2 +
    2244*d.H*d.T - 10659*d.R^2 + 21318*d.R*d.T - 8721*d.T^2 - 12540*d.h4 - 21318*d.r4 - 17442*d.t4

theorem Centred.TR40 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).TR40 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 18) (r := 4) (n := 19) g.nt g.nr g.tr
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 0 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_19_22, k19_18_18, k19_18_19, k19_18_20, k19_18_21,
    k19_17_18, k19_17_19, k19_17_20, k19_16_18, k19_16_19, k19_15_18, k18_19_18, k18_19_19,
    k18_19_20, k18_19_21, k18_18_18, k18_18_19, k18_18_20, k18_17_18, k18_17_19, k18_16_18,
    k17_19_18, k17_19_19, k17_19_20, k17_18_18, k17_18_19, k17_17_18, k16_19_18, k16_19_19,
    k16_18_18, k15_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.TR40,series]
  apply Int.eq_of_mul_eq_mul_left (show (359424:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.XR41 (d : Series) : Int :=
  -3080*d.A^4 + 12320*d.A^3*d.C + 12320*d.A^3*d.U - 18480*d.A^2*d.C^2 - 36960*d.A^2*d.C*d.U -
    1320*d.A^2*d.J - 1320*d.A^2*d.K - 22440*d.A^2*d.R + 5280*d.A^2*d.U^2 + 17952*d.A^2*d.X +
    12320*d.A*d.C^3 + 36960*d.A*d.C^2*d.U + 2640*d.A*d.C*d.J + 2640*d.A*d.C*d.K + 44880*d.A*d.C*d.R
    - 10560*d.A*d.C*d.U^2 - 35904*d.A*d.C*d.X + 26400*d.A*d.J*d.U - 21120*d.A*d.K*d.U +
    44880*d.A*d.R*d.U - 35200*d.A*d.U^3 - 35904*d.A*d.U*d.X + 8800*d.A*d.j + 8800*d.A*d.k +
    29920*d.A*d.r - 3080*d.C^4 - 12320*d.C^3*d.U - 1320*d.C^2*d.J - 1320*d.C^2*d.K - 22440*d.C^2*d.R
    + 5280*d.C^2*d.U^2 + 17952*d.C^2*d.X - 26400*d.C*d.J*d.U + 21120*d.C*d.K*d.U - 44880*d.C*d.R*d.U
    + 35200*d.C*d.U^3 + 35904*d.C*d.U*d.X - 8800*d.C*d.j - 8800*d.C*d.k - 29920*d.C*d.r + 3135*d.J^2
    - 5610*d.J*d.K - 25080*d.J*d.U^2 + 1122*d.J*d.X + 3135*d.K^2 + 22440*d.K*d.U^2 + 1122*d.K*d.X -
    10659*d.R^2 + 21318*d.R*d.X + 16720*d.U^4 - 4488*d.U^2*d.X - 16720*d.U*d.j - 880*d.U*d.k -
    29920*d.U*d.r - 8721*d.X^2 - 6270*d.j4 - 6270*d.k4 - 21318*d.r4 - 17442*d.x4

theorem Centred.XR41 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XR41 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 18) (r := 4) (n := 19) g.nx g.nr g.xr
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 1 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_19_22, k19_18_18, k19_18_19, k19_18_20, k19_18_21,
    k19_17_18, k19_17_19, k19_17_20, k19_16_18, k19_16_19, k19_15_18, k18_19_18, k18_19_19,
    k18_19_20, k18_19_21, k18_18_18, k18_18_19, k18_18_20, k18_17_18, k18_17_19, k18_16_18,
    k17_19_18, k17_19_19, k17_19_20, k17_18_18, k17_18_19, k17_17_18, k16_19_18, k16_19_19,
    k16_18_18, k15_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XR41,series]
  apply Int.eq_of_mul_eq_mul_left (show (359424:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.TY40 (d : Series) : Int :=
  11965*d.A^4 + 2728*d.A^3*d.C - 52360*d.A^3*d.U + 198*d.A^2*d.C^2 - 4488*d.A^2*d.C*d.U -
    21318*d.A^2*d.J + 20922*d.A^2*d.K + 510*d.A^2*d.T + 85272*d.A^2*d.U^2 - 1122*d.A^2*d.Y +
    2640*d.A*d.C*d.K + 4488*d.A*d.C*d.T + 46200*d.A*d.J*d.U - 43560*d.A*d.K*d.U + 4488*d.A*d.T*d.U -
    61600*d.A*d.U^3 + 15400*d.A*d.j + 2200*d.A*d.k - 23256*d.A*d.t + 29920*d.A*d.y - 33*d.C^4 -
    1122*d.C^2*d.T + 1122*d.C^2*d.Y - 1320*d.C*d.J*d.U - 1320*d.C*d.K*d.U - 4488*d.C*d.T*d.U +
    1760*d.C*d.U^3 - 440*d.C*d.j - 440*d.C*d.k - 1496*d.C*d.y + 3135*d.J^2 - 5610*d.J*d.K +
    1122*d.J*d.T - 25080*d.J*d.U^2 + 3135*d.K^2 + 1122*d.K*d.T + 22440*d.K*d.U^2 - 8721*d.T^2 -
    4488*d.T*d.U^2 + 21318*d.T*d.Y + 16720*d.U^4 - 16720*d.U*d.j - 880*d.U*d.k + 26928*d.U*d.t -
    29920*d.U*d.y - 10659*d.Y^2 - 6270*d.j4 - 6270*d.k4 - 17442*d.t4 - 21318*d.y4

theorem Centred.TY40 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).TY40 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 4) (n := 19) g.nt g.ny g.ty
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 0 2 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_19_22, k19_18_18, k19_18_19, k19_18_20, k19_18_21,
    k19_17_18, k19_17_19, k19_17_20, k19_16_18, k19_16_19, k19_15_18, k18_19_18, k18_19_19,
    k18_19_20, k18_19_21, k18_18_18, k18_18_19, k18_18_20, k18_17_18, k18_17_19, k18_16_18,
    k17_19_18, k17_19_19, k17_19_20, k17_18_18, k17_18_19, k17_17_18, k16_19_18, k16_19_19,
    k16_18_18, k15_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.TY40,series]
  apply Int.eq_of_mul_eq_mul_left (show (359424:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

end Queen75.Rect39
