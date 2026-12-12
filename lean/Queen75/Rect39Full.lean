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

def Series.FL40 (d : Series) : Int :=
  8567*d.A^4 + 1452*d.A^3*d.C - 36236*d.A^3*d.U + 27*d.A^2*d.C^2 - 3180*d.A^2*d.C*d.U - 90*d.A^2*d.H
    - 14325*d.A^2*d.J + 14235*d.A^2*d.K - 357*d.A^2*d.R + 198*d.A^2*d.T + 57300*d.A^2*d.U^2 +
    198*d.A^2*d.X - 357*d.A^2*d.Y + 24*d.A*d.C^3 + 72*d.A*d.C^2*d.U + 768*d.A*d.C*d.H -
    456*d.A*d.C*d.J + 1224*d.A*d.C*d.K - 840*d.A*d.C*d.R + 2268*d.A*d.C*d.T + 1824*d.A*d.C*d.U^2 +
    2268*d.A*d.C*d.X - 840*d.A*d.C*d.Y + 768*d.A*d.H*d.U + 30168*d.A*d.J*d.U - 29400*d.A*d.K*d.U -
    840*d.A*d.R*d.U + 2268*d.A*d.T*d.U - 40224*d.A*d.U^3 + 2268*d.A*d.U*d.X - 840*d.A*d.U*d.Y +
    11152*d.A*d.h + 10056*d.A*d.j + 1096*d.A*d.k + 20720*d.A*d.r - 16872*d.A*d.t + 20720*d.A*d.y -
    6*d.C^4 - 24*d.C^3*d.U + 36*d.C^2*d.H + 18*d.C^2*d.J + 18*d.C^2*d.K + 420*d.C^2*d.R -
    357*d.C^2*d.T - 72*d.C^2*d.U^2 - 357*d.C^2*d.X + 420*d.C^2*d.Y - 768*d.C*d.H*d.U +
    72*d.C*d.J*d.U - 840*d.C*d.K*d.U + 840*d.C*d.R*d.U - 2268*d.C*d.T*d.U - 96*d.C*d.U^3 -
    2268*d.C*d.U*d.X + 840*d.C*d.U*d.Y + 48*d.C*d.h + 24*d.C*d.j + 24*d.C*d.k + 192*d.H^2 +
    192*d.H*d.J + 192*d.H*d.K - 420*d.H*d.R + 1134*d.H*d.T - 768*d.H*d.U^2 + 1134*d.H*d.X -
    420*d.H*d.Y + 1986*d.J^2 - 3780*d.J*d.K - 210*d.J*d.R + 567*d.J*d.T - 15888*d.J*d.U^2 +
    567*d.J*d.X - 210*d.J*d.Y + 1986*d.K^2 - 210*d.K*d.R + 567*d.K*d.T + 15120*d.K*d.U^2 +
    567*d.K*d.X - 210*d.K*d.Y - 7770*d.R^2 + 14763*d.R*d.T + 840*d.R*d.U^2 + 14763*d.R*d.X -
    15540*d.R*d.Y - 6327*d.T^2 - 2268*d.T*d.U^2 - 12654*d.T*d.X + 14763*d.T*d.Y + 10592*d.U^4 -
    2268*d.U^2*d.X + 840*d.U^2*d.Y - 11152*d.U*d.h - 10592*d.U*d.j - 560*d.U*d.k - 20720*d.U*d.r +
    18648*d.U*d.t - 20720*d.U*d.y - 6327*d.X^2 + 14763*d.X*d.Y - 7770*d.Y^2 - 7944*d.h4 - 3972*d.j4
    - 3972*d.k4 - 15540*d.r4 - 12654*d.t4 - 12654*d.x4 - 15540*d.y4

theorem Centred.FL40 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).FL40 = 0 := by
  have lx : (X++T).length = 39 := (by rw [List.length_append,g.lx,g.lt])
  have ly : (Y++R).length = 37 := (by rw [List.length_append,g.ly,g.lr])
  have h := mixed_zero (k := 38) (r := 4) (n := 38) g.nxt g.nyr g.whole
    (by omega) (by omega) (by decide) (by rw [List.length_append,g.lh,g.lj]) (by rw [List.length_append,g.lh,g.lk])
    (by decide) 0 2 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k38_38_38, k38_38_39, k38_38_40, k38_38_41, k38_38_42, k38_37_38, k38_37_39, k38_37_40, k38_37_41,
    k38_36_38, k38_36_39, k38_36_40, k38_35_38, k38_35_39, k38_34_38, k37_38_38, k37_38_39,
    k37_38_40, k37_38_41, k37_37_38, k37_37_39, k37_37_40, k37_36_38, k37_36_39, k37_35_38,
    k36_38_38, k36_38_39, k36_38_40, k36_37_38, k36_37_39, k36_36_38, k35_38_38, k35_38_39,
    k35_37_38, k34_38_38,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.FL40,series]
  apply Int.eq_of_mul_eq_mul_left (show (188653639680:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

def Series.FL42 (d : Series) : Int :=
  -20151*d.A^4 - 1072*d.A^3*d.C + 82928*d.A^3*d.U - 72*d.A^2*d.C^2 - 144*d.A^2*d.C*d.U +
    72*d.A^2*d.H + 31956*d.A^2*d.J - 31884*d.A^2*d.K + 840*d.A^2*d.R - 714*d.A^2*d.T -
    127824*d.A^2*d.U^2 - 714*d.A^2*d.X + 840*d.A^2*d.Y + 48*d.A*d.C^3 + 144*d.A*d.C^2*d.U -
    1824*d.A*d.C*d.H - 912*d.A*d.C*d.J - 912*d.A*d.C*d.K - 1680*d.A*d.C*d.R - 1680*d.A*d.C*d.T +
    3648*d.A*d.C*d.U^2 - 1680*d.A*d.C*d.X - 1680*d.A*d.C*d.Y - 1824*d.A*d.H*d.U - 65664*d.A*d.J*d.U
    + 63840*d.A*d.K*d.U - 1680*d.A*d.R*d.U - 1680*d.A*d.T*d.U + 87552*d.A*d.U^3 - 1680*d.A*d.U*d.X -
    1680*d.A*d.U*d.Y - 22496*d.A*d.h - 21888*d.A*d.j - 608*d.A*d.k - 41440*d.A*d.r + 39368*d.A*d.t -
    41440*d.A*d.y + 9*d.C^4 - 48*d.C^3*d.U + 72*d.C^2*d.H + 36*d.C^2*d.J + 36*d.C^2*d.K -
    714*d.C^2*d.R + 840*d.C^2*d.T - 144*d.C^2*d.U^2 + 840*d.C^2*d.X - 714*d.C^2*d.Y +
    1824*d.C*d.H*d.U + 1824*d.C*d.J*d.U + 1680*d.C*d.R*d.U + 1680*d.C*d.T*d.U - 2432*d.C*d.U^3 +
    1680*d.C*d.U*d.X + 1680*d.C*d.U*d.Y + 1216*d.C*d.h + 608*d.C*d.j + 608*d.C*d.k + 2072*d.C*d.r +
    2072*d.C*d.y - 456*d.H^2 - 456*d.H*d.J - 456*d.H*d.K - 840*d.H*d.R - 840*d.H*d.T +
    1824*d.H*d.U^2 - 840*d.H*d.X - 840*d.H*d.Y - 4218*d.J^2 + 7980*d.J*d.K - 420*d.J*d.R -
    420*d.J*d.T + 33744*d.J*d.U^2 - 420*d.J*d.X - 420*d.J*d.Y - 4218*d.K^2 - 420*d.K*d.R -
    420*d.K*d.T - 31920*d.K*d.U^2 - 420*d.K*d.X - 420*d.K*d.Y + 14763*d.R^2 - 31080*d.R*d.T +
    1680*d.R*d.U^2 - 31080*d.R*d.X + 29526*d.R*d.Y + 14763*d.T^2 + 1680*d.T*d.U^2 + 29526*d.T*d.X -
    31080*d.T*d.Y - 22496*d.U^4 + 1680*d.U^2*d.X + 1680*d.U^2*d.Y + 22496*d.U*d.h + 22496*d.U*d.j +
    41440*d.U*d.r - 41440*d.U*d.t + 41440*d.U*d.y + 14763*d.X^2 - 31080*d.X*d.Y + 14763*d.Y^2 +
    16872*d.h4 + 8436*d.j4 + 8436*d.k4 + 29526*d.r4 + 29526*d.t4 + 29526*d.x4 + 29526*d.y4

theorem Centred.FL42 {u : Int} (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).FL42 = 0 := by
  have lx : (X++T).length = 39 := (by rw [List.length_append,g.lx,g.lt])
  have ly : (Y++R).length = 37 := (by rw [List.length_append,g.ly,g.lr])
  have h := mixed_zero (k := 36) (r := 4) (n := 38) g.nxt g.nyr g.whole
    (by omega) (by omega) (by decide) (by rw [List.length_append,g.lh,g.lj]) (by rw [List.length_append,g.lh,g.lk])
    (by decide) 2 0 (by omega) (by omega)
  simp only [mixed,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    (show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k38_38_36, k38_38_37, k38_38_38, k38_38_39, k38_38_40, k38_37_36, k38_37_37, k38_37_38, k38_37_39,
    k38_36_36, k38_36_37, k38_36_38, k38_35_36, k38_35_37, k38_34_36, k37_38_36, k37_38_37,
    k37_38_38, k37_38_39, k37_37_36, k37_37_37, k37_37_38, k37_36_36, k37_36_37, k37_35_36,
    k36_38_36, k36_38_37, k36_38_38, k36_37_36, k36_37_37, k36_36_36, k35_38_36, k35_38_37,
    k35_37_36, k34_38_36,
    E_mul0,E_mul1,E_mul2,E_mul3,E_mul4,H_mul0,H_mul1,H_mul2,H_mul3,H_mul4,
    Full.join_sq,Full.join_sum,Full.join_cube,Full.join_fourth,g.sx,g.cu,g.r0,g.h0,g.js,g.ks,
    Int.zero_mul,Int.mul_zero,Int.add_zero,Int.zero_add] at h
  simp only [Series.FL42,series]
  apply Int.eq_of_mul_eq_mul_left (show (94326819840:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

end Queen75.Rect39
