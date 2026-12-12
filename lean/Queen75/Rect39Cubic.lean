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

def Series.XY31 (d : Series) : Int :=
  323*d.C^3 - 969*d.C*d.X + 969*d.C*d.Y - 380*d.h - 646*d.y

theorem Centred.XY31 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XY31 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 3) (n := 19) g.nx g.ny g.xy
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 1 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_18_18, k19_18_19, k19_18_20, k19_17_18, k19_17_19,
    k19_16_18, k18_19_18, k18_19_19, k18_19_20, k18_18_18, k18_18_19, k18_17_18, k17_19_18,
    k17_19_19, k17_18_18, k16_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XY31,series]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.TR30 (d : Series) : Int :=
  -380*d.h - 646*d.r

theorem Centred.TR30 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).TR30 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 18) (r := 3) (n := 19) g.nt g.nr g.tr
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 0 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_18_18, k19_18_19, k19_18_20, k19_17_18, k19_17_19,
    k19_16_18, k18_19_18, k18_19_19, k18_19_20, k18_18_18, k18_18_19, k18_17_18, k17_19_18,
    k17_19_19, k17_18_18, k16_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.TR30,series]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.XR30 (d : Series) : Int :=
  -160*d.A^2*d.U + 320*d.A*d.C*d.U - 80*d.A*d.J + 80*d.A*d.K + 320*d.A*d.U^2 - 160*d.C^2*d.U +
    80*d.C*d.J - 80*d.C*d.K - 320*d.C*d.U^2 + 75*d.J*d.U - 85*d.K*d.U - 170*d.R*d.U - 100*d.U^3 +
    153*d.U*d.X + 25*d.j - 25*d.k

theorem Centred.XR30 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XR30 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 19) (r := 3) (n := 19) g.nx g.nr g.xr
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 0 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_19, k19_19_20, k19_19_21, k19_19_22, k19_18_19, k19_18_20, k19_18_21, k19_17_19, k19_17_20,
    k19_16_19, k18_19_19, k18_19_20, k18_19_21, k18_18_19, k18_18_20, k18_17_19, k17_19_19,
    k17_19_20, k17_18_19, k16_19_19,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XR30,series]
  apply Int.eq_of_mul_eq_mul_left (show (94887936:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.XR31 (d : Series) : Int :=
  320*d.A^3 - 960*d.A^2*d.C - 960*d.A^2*d.U + 960*d.A*d.C^2 + 1920*d.A*d.C*d.U + 30*d.A*d.J +
    30*d.A*d.K + 1020*d.A*d.R - 120*d.A*d.U^2 - 918*d.A*d.X - 320*d.C^3 - 960*d.C^2*d.U - 30*d.C*d.J
    - 30*d.C*d.K - 1020*d.C*d.R + 120*d.C*d.U^2 + 918*d.C*d.X - 570*d.J*d.U + 510*d.K*d.U -
    1020*d.R*d.U + 760*d.U^3 + 918*d.U*d.X - 190*d.j - 190*d.k - 646*d.r

theorem Centred.XR31 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).XR31 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 18) (r := 3) (n := 19) g.nx g.nr g.xr
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 1 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_18_18, k19_18_19, k19_18_20, k19_17_18, k19_17_19,
    k19_16_18, k18_19_18, k18_19_19, k18_19_20, k18_18_18, k18_18_19, k18_17_18, k17_19_18,
    k17_19_19, k17_18_18, k16_19_18,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.XR31,series]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.TY31 (d : Series) : Int :=
  -697*d.A^3 + 2100*d.A^2*d.U + 51*d.A*d.C^2 - 120*d.A*d.C*d.U + 540*d.A*d.J - 540*d.A*d.K +
    969*d.A*d.T - 2160*d.A*d.U^2 - 969*d.A*d.Y - 42*d.C^2*d.U - 30*d.C*d.J + 30*d.C*d.K +
    120*d.C*d.U^2 - 570*d.J*d.U + 510*d.K*d.U - 1020*d.T*d.U + 760*d.U^3 + 918*d.U*d.Y - 190*d.j +
    190*d.k + 646*d.t

theorem Centred.TY31 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).TY31 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 17) (r := 3) (n := 19) g.nt g.ny g.ty
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 1 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_17, k19_19_18, k19_19_19, k19_19_20, k19_18_17, k19_18_18, k19_18_19, k19_17_17, k19_17_18,
    k19_16_17, k18_19_17, k18_19_18, k18_19_19, k18_18_17, k18_18_18, k18_17_17, k17_19_17,
    k17_19_18, k17_18_17, k16_19_17,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.TY31,series]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.FL30 (d : Series) : Int :=
  -1318*d.A^3 + 9*d.A^2*d.C + 4278*d.A^2*d.U - 60*d.A*d.C^2 - 120*d.A*d.C*d.U + 120*d.A*d.H +
    1140*d.A*d.J - 1020*d.A*d.K + 2220*d.A*d.R - 1998*d.A*d.T - 4560*d.A*d.U^2 - 1998*d.A*d.X +
    2220*d.A*d.Y + 60*d.C^2*d.U - 60*d.C*d.H - 30*d.C*d.J - 30*d.C*d.K - 111*d.C*d.T + 120*d.C*d.U^2
    - 111*d.C*d.X - 120*d.H*d.U - 1200*d.J*d.U + 1080*d.K*d.U - 2220*d.R*d.U + 1998*d.T*d.U +
    1600*d.U^3 + 1998*d.U*d.X - 2220*d.U*d.Y - 800*d.h - 400*d.j - 400*d.k - 1480*d.r - 1480*d.y

theorem Centred.FL30 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).FL30 = 0 := by
  have lx : (X++T).length = 39 := (by rw [List.length_append,g.lx,g.lt])
  have ly : (Y++R).length = 37 := (by rw [List.length_append,g.ly,g.lr])
  have h := mixed_zero (k := 38) (r := 3) (n := 38) g.nxt g.nyr g.whole
    (by omega) (by omega) (by decide) (by rw [List.length_append,g.lh,g.lj]) (by rw [List.length_append,g.lh,g.lk])
    (by decide) 0 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k38_38_38, k38_38_39, k38_38_40, k38_38_41, k38_37_38, k38_37_39, k38_37_40, k38_36_38, k38_36_39,
    k38_35_38, k37_38_38, k37_38_39, k37_38_40, k37_37_38, k37_37_39, k37_36_38, k36_38_38,
    k36_38_39, k36_37_38, k35_38_38,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.FL30,series]
  apply Int.eq_of_mul_eq_mul_left (show (2641150955520:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

end Queen75.Rect39
