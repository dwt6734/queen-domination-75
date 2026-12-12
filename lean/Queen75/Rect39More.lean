import Queen75.Rect39Raw

/-!
# Coefficient equations

The two digits indicate the order and the horizontal multiplier
degree, respectively. Every coefficient is obtained by expanding
the vanishing grid functional in the kernel.
-/
namespace Queen75.Rect39
open Queen75.ZI
open Queen75.Even (sq)
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

variable {X T Y R H J K : List Int}

private theorem k19_15_17 : Unpaired.coeff 19 15 17 = 0 := by decide +kernel
private theorem k18_16_17 : Unpaired.coeff 18 16 17 = -25740 := by decide +kernel
private theorem k17_17_17 : Unpaired.coeff 17 17 17 = 0 := by decide +kernel
private theorem k16_18_17 : Unpaired.coeff 16 18 17 = 25740 := by decide +kernel
private theorem k15_19_17 : Unpaired.coeff 15 19 17 = 0 := by decide +kernel

def Raw.TR30 (d : Raw) : Int :=
  969*d.A^2*d.B - 918*d.A^2*d.D - 323*d.B^3 + 1020*d.B^2*d.D - 1020*d.B*d.D^2 - 969*d.B*d.R +
    969*d.B*d.T + 320*d.D^3 + 60*d.D*d.H + 1020*d.D*d.R - 918*d.D*d.T - 380*d.h - 646*d.r

theorem Grid.TR30 (g : Grid X T Y R H J K) (u : Int) :
    (data X T Y R H J K u).TR30 = 0 := by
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Raw.TR30,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.TY30 (d : Raw) : Int :=
  969*d.A^2*d.S - 918*d.A^2*d.V + 510*d.A*d.J - 510*d.A*d.K - 2040*d.A*d.S*d.U + 2040*d.A*d.U*d.V -
    540*d.J*d.U + 30*d.J*d.V + 540*d.K*d.U + 30*d.K*d.V - 323*d.S^3 + 1020*d.S^2*d.V + 969*d.S*d.T +
    1020*d.S*d.U^2 - 1020*d.S*d.V^2 - 969*d.S*d.Y - 918*d.T*d.V - 1080*d.U^2*d.V + 320*d.V^3 +
    1020*d.V*d.Y - 190*d.j - 190*d.k - 646*d.y

theorem Grid.TY30 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).TY30 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 3) (n := 19) g.nt g.ny g.ty
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 0 1 (by omega) (by omega)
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.TY30,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.XY31 (d : Raw) : Int :=
  320*d.D^3 - 1020*d.D^2*d.S + 60*d.D*d.H + 1020*d.D*d.S^2 - 918*d.D*d.X + 1020*d.D*d.Y - 323*d.S^3
    + 969*d.S*d.X - 969*d.S*d.Y - 380*d.h - 646*d.y

theorem Grid.XY31 (g : Grid X T Y R H J K) (u : Int) :
    (data X T Y R H J K u).XY31 = 0 := by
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Raw.XY31,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.TR41 (d : Raw) : Int :=
  323*d.A^3*d.B - 306*d.A^3*d.D - 323*d.A*d.B^3 + 1020*d.A*d.B^2*d.D - 1020*d.A*d.B*d.D^2 -
    969*d.A*d.B*d.R + 969*d.A*d.B*d.T + 320*d.A*d.D^3 + 60*d.A*d.D*d.H + 1020*d.A*d.D*d.R -
    918*d.A*d.D*d.T - 380*d.A*d.h - 646*d.A*d.r + 646*d.B*d.t - 612*d.D*d.t

theorem Grid.TR41 (g : Grid X T Y R H J K) (u : Int) :
    (data X T Y R H J K u).TR41 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 17) (r := 4) (n := 19) g.nt g.nr g.tr
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 1 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_17, k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_18_17, k19_18_18, k19_18_19, k19_18_20,
    k19_17_17, k19_17_18, k19_17_19, k19_16_17, k19_16_18, k19_15_17, k18_19_17, k18_19_18,
    k18_19_19, k18_19_20, k18_18_17, k18_18_18, k18_18_19, k18_17_17, k18_17_18, k18_16_17,
    k17_19_17, k17_19_18, k17_19_19, k17_18_17, k17_18_18, k17_17_17, k16_19_17, k16_19_18,
    k16_18_17, k15_19_17,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Raw.TR41,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.TY41 (d : Raw) : Int :=
  323*d.A^3*d.S - 306*d.A^3*d.V + 255*d.A^2*d.J - 255*d.A^2*d.K - 1020*d.A^2*d.S*d.U +
    1020*d.A^2*d.U*d.V - 540*d.A*d.J*d.U + 30*d.A*d.J*d.V + 540*d.A*d.K*d.U + 30*d.A*d.K*d.V -
    323*d.A*d.S^3 + 1020*d.A*d.S^2*d.V + 969*d.A*d.S*d.T + 1020*d.A*d.S*d.U^2 - 1020*d.A*d.S*d.V^2 -
    969*d.A*d.S*d.Y - 918*d.A*d.T*d.V - 1080*d.A*d.U^2*d.V + 320*d.A*d.V^3 + 1020*d.A*d.V*d.Y -
    190*d.A*d.j - 190*d.A*d.k - 646*d.A*d.y - 255*d.J*d.S^2 - 30*d.J*d.S*d.U + 540*d.J*d.S*d.V +
    255*d.J*d.T + 270*d.J*d.U^2 - 270*d.J*d.V^2 - 255*d.J*d.Y + 255*d.K*d.S^2 - 30*d.K*d.S*d.U -
    540*d.K*d.S*d.V - 255*d.K*d.T - 270*d.K*d.U^2 + 270*d.K*d.V^2 + 255*d.K*d.Y + 306*d.S^3*d.U -
    1020*d.S^2*d.U*d.V - 1020*d.S*d.T*d.U - 320*d.S*d.U^3 + 1080*d.S*d.U*d.V^2 + 918*d.S*d.U*d.Y -
    190*d.S*d.j + 190*d.S*d.k + 646*d.S*d.t + 1020*d.T*d.U*d.V + 360*d.U^3*d.V - 360*d.U*d.V^3 -
    1020*d.U*d.V*d.Y + 180*d.U*d.j + 180*d.U*d.k + 612*d.U*d.y + 180*d.V*d.j - 180*d.V*d.k -
    612*d.V*d.t

theorem Grid.TY41 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).TY41 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 17) (r := 4) (n := 19) g.nt g.ny g.ty
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 1 1 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_17, k19_19_18, k19_19_19, k19_19_20, k19_19_21, k19_18_17, k19_18_18, k19_18_19, k19_18_20,
    k19_17_17, k19_17_18, k19_17_19, k19_16_17, k19_16_18, k19_15_17, k18_19_17, k18_19_18,
    k18_19_19, k18_19_20, k18_18_17, k18_18_18, k18_18_19, k18_17_17, k18_17_18, k18_16_17,
    k17_19_17, k17_19_18, k17_19_19, k17_18_17, k17_18_18, k17_17_17, k16_19_17, k16_19_18,
    k16_18_17, k15_19_17,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.TY41,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

end Queen75.Rect39
