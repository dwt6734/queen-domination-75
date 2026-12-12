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

def Raw.XY21 (d : Raw) : Int :=
  -20*d.D^2 + 40*d.D*d.S - 19*d.S^2 + 19*d.X - 19*d.Y

theorem Grid.XY21 (g : Grid X T Y R H J K) (u : Int) :
    (data X T Y R H J K u).XY21 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 2) (n := 19) g.nx g.ny g.xy
    (by omega) (by omega) (by decide) g.lh g.lh
    (by decide) 1 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_18_18, k19_18_19, k19_17_18, k18_19_18, k18_19_19, k18_18_18,
    k17_19_18,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Raw.XY21,data]
  apply Int.eq_of_mul_eq_mul_left (show (806547456:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.XR20 (d : Raw) : Int :=
  -4*d.B*d.U + d.J - d.K + 4*d.U*d.V

theorem Grid.XR20 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).XR20 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 19) (r := 2) (n := 19) g.nx g.nr g.xr
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 0 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_19, k19_19_20, k19_19_21, k19_18_19, k19_18_20, k19_17_19, k18_19_19, k18_19_20, k18_18_19,
    k17_19_19,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.XR20,data]
  apply Int.eq_of_mul_eq_mul_left (show (8065474560:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.TY20 (d : Raw) : Int :=
  19*d.A^2 - 40*d.A*d.U - 19*d.S^2 + 40*d.S*d.V + 19*d.T + 20*d.U^2 - 20*d.V^2 - 19*d.Y

theorem Grid.TY20 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).TY20 = 0 := by
  have lx : T.length = 19 := g.lt
  have ly : Y.length = 19 := g.ly
  have h := mixed_zero (k := 18) (r := 2) (n := 19) g.nt g.ny g.ty
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 0 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k19_19_18, k19_19_19, k19_19_20, k19_18_18, k19_18_19, k19_17_18, k18_19_18, k18_19_19, k18_18_18,
    k17_19_18,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.TY20,data]
  apply Int.eq_of_mul_eq_mul_left (show (806547456:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.FL20 (d : Raw) : Int :=
  703*d.A^2 - 1480*d.A*d.U - 740*d.B^2 + 1480*d.B*d.D - 1480*d.B*d.S + 1480*d.B*d.V - 720*d.D^2 +
    1480*d.D*d.S - 1440*d.D*d.V - 20*d.H - 10*d.J - 10*d.K - 740*d.R - 740*d.S^2 + 1480*d.S*d.V +
    703*d.T + 760*d.U^2 - 720*d.V^2 + 703*d.X - 740*d.Y

theorem Grid.FL20 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).FL20 = 0 := by
  have lx : (X++T).length = 39 := (by rw [List.length_append,g.lx,g.lt])
  have ly : (Y++R).length = 37 := (by rw [List.length_append,g.ly,g.lr])
  have h := mixed_zero (k := 38) (r := 2) (n := 38) g.nxt g.nyr g.whole
    (by omega) (by omega) (by decide) (by rw [List.length_append,g.lh,g.lj]) (by rw [List.length_append,g.lh,g.lk])
    (by decide) 0 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k38_38_38, k38_38_39, k38_38_40, k38_37_38, k38_37_39, k38_36_38, k37_38_38, k37_38_39, k37_37_38,
    k36_38_38,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.FL20,data]
  apply Int.eq_of_mul_eq_mul_left (show (7923452866560:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.XR30 (d : Raw) : Int :=
  -170*d.B^2*d.U + 85*d.B*d.J - 85*d.B*d.K + 340*d.B*d.U*d.V - 5*d.J*d.U - 80*d.J*d.V - 5*d.K*d.U +
    80*d.K*d.V - 170*d.R*d.U + 60*d.U^3 - 160*d.U*d.V^2 + 153*d.U*d.X + 25*d.j - 25*d.k

theorem Grid.XR30 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).XR30 = 0 := by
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.XR30,data]
  apply Int.eq_of_mul_eq_mul_left (show (94887936:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.TY31 (d : Raw) : Int :=
  323*d.A^3 - 1020*d.A^2*d.U - 969*d.A*d.S^2 + 2040*d.A*d.S*d.V + 969*d.A*d.T + 1020*d.A*d.U^2 -
    1020*d.A*d.V^2 - 969*d.A*d.Y - 510*d.J*d.S - 30*d.J*d.U + 540*d.J*d.V + 510*d.K*d.S - 30*d.K*d.U
    - 540*d.K*d.V + 918*d.S^2*d.U - 2040*d.S*d.U*d.V - 1020*d.T*d.U - 320*d.U^3 + 1080*d.U*d.V^2 +
    918*d.U*d.Y - 190*d.j + 190*d.k + 646*d.t

theorem Grid.TY31 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).TY31 = 0 := by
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.TY31,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.FL31 (d : Raw) : Int :=
  703*d.A^3 - 2220*d.A^2*d.U - 2220*d.A*d.B^2 + 4440*d.A*d.B*d.D - 4440*d.A*d.B*d.S +
    4440*d.A*d.B*d.V - 2160*d.A*d.D^2 + 4440*d.A*d.D*d.S - 4320*d.A*d.D*d.V - 60*d.A*d.H -
    30*d.A*d.J - 30*d.A*d.K - 2220*d.A*d.R - 2220*d.A*d.S^2 + 4440*d.A*d.S*d.V + 2109*d.A*d.T +
    2280*d.A*d.U^2 - 2160*d.A*d.V^2 + 2109*d.A*d.X - 2220*d.A*d.Y + 2220*d.B^2*d.U -
    4560*d.B*d.D*d.U - 1140*d.B*d.J + 1140*d.B*d.K + 4440*d.B*d.S*d.U - 4560*d.B*d.U*d.V +
    2280*d.D^2*d.U + 1140*d.D*d.J - 1140*d.D*d.K - 4560*d.D*d.S*d.U + 4560*d.D*d.U*d.V -
    1140*d.J*d.S + 1140*d.J*d.V + 1140*d.K*d.S - 1140*d.K*d.V + 2220*d.R*d.U + 2220*d.S^2*d.U -
    4560*d.S*d.U*d.V - 2220*d.T*d.U - 760*d.U^3 + 2280*d.U*d.V^2 - 2220*d.U*d.X + 2220*d.U*d.Y -
    380*d.j + 380*d.k + 1406*d.t

theorem Grid.FL31 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).FL31 = 0 := by
  have lx : (X++T).length = 39 := (by rw [List.length_append,g.lx,g.lt])
  have ly : (Y++R).length = 37 := (by rw [List.length_append,g.ly,g.lr])
  have h := mixed_zero (k := 37) (r := 3) (n := 38) g.nxt g.nyr g.whole
    (by omega) (by omega) (by decide) (by rw [List.length_append,g.lh,g.lj]) (by rw [List.length_append,g.lh,g.lk])
    (by decide) 1 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k38_38_37, k38_38_38, k38_38_39, k38_38_40, k38_37_37, k38_37_38, k38_37_39, k38_36_37, k38_36_38,
    k38_35_37, k37_38_37, k37_38_38, k37_38_39, k37_37_37, k37_37_38, k37_36_37, k36_38_37,
    k36_38_38, k36_37_37, k35_38_37,
    E_mul0,E_mul1,E_mul2,E_mul3,H_mul0,H_mul1,H_mul2,H_mul3,
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.FL31,data]
  apply Int.eq_of_mul_eq_mul_left (show (2641150955520:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.XR31 (d : Raw) : Int :=
  -323*d.B^3 + 1020*d.B^2*d.V - 969*d.B*d.R + 1020*d.B*d.U^2 - 1020*d.B*d.V^2 + 969*d.B*d.X -
    540*d.J*d.U + 30*d.J*d.V + 540*d.K*d.U + 30*d.K*d.V + 1020*d.R*d.V - 1080*d.U^2*d.V + 320*d.V^3
    - 918*d.V*d.X - 190*d.j - 190*d.k - 646*d.r

theorem Grid.XR31 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).XR31 = 0 := by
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
    Full.join_sq,Full.join_sum,Full.join_cube,g.sx,g.cu,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  rw [show K.sum = J.sum+u+u by omega] at h
  simp only [Raw.XR31,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Raw.XR42 (d : Raw) : Int :=
  306*d.B^3*d.U - 255*d.B^2*d.J + 255*d.B^2*d.K - 1020*d.B^2*d.U*d.V - 30*d.B*d.J*d.U +
    540*d.B*d.J*d.V - 30*d.B*d.K*d.U - 540*d.B*d.K*d.V + 918*d.B*d.R*d.U - 320*d.B*d.U^3 +
    1080*d.B*d.U*d.V^2 - 1020*d.B*d.U*d.X - 190*d.B*d.j + 190*d.B*d.k - 255*d.J*d.R + 270*d.J*d.U^2
    - 270*d.J*d.V^2 + 255*d.J*d.X + 255*d.K*d.R - 270*d.K*d.U^2 + 270*d.K*d.V^2 - 255*d.K*d.X -
    1020*d.R*d.U*d.V + 360*d.U^3*d.V - 360*d.U*d.V^3 + 1020*d.U*d.V*d.X + 180*d.U*d.j + 180*d.U*d.k
    + 612*d.U*d.r + 180*d.V*d.j - 180*d.V*d.k

theorem Grid.XR42 (g : Grid X T Y R H J K) (u : Int) (eq : K.sum - J.sum = 2*u) :
    (data X T Y R H J K u).XR42 = 0 := by
  have lx : X.length = 20 := g.lx
  have ly : R.length = 18 := g.lr
  have h := mixed_zero (k := 17) (r := 4) (n := 19) g.nx g.nr g.xr
    (by omega) (by omega) (by decide) g.lj g.lk
    (by decide) 2 0 (by omega) (by omega)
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
  simp only [Raw.XR42,data]
  apply Int.eq_of_mul_eq_mul_left (show (15814656:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

end Queen75.Rect39
