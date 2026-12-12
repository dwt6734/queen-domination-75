import Queen75.Rect39More
import Queen75.Rect39Factors

/-!
# Four residual equations for the nonzero branch

All terms use the integral row origin, so V in this file is
the second-colour row sum before subtracting the mean of Y.
Each equality is a polynomial certificate in the grid equations.
In particular the last product needs no substitution or resultant.
-/
namespace Queen75.Rect39
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

structure More (d : Raw)  : Prop extends Equations d where
  tr : d.TR30 = 0
  ty : d.TY30 = 0
  xy : d.XY31 = 0
  tr4 : d.TR41 = 0
  ty4 : d.TY41 = 0

theorem Grid.more {X T Y R H J K : List Int} (g : Grid X T Y R H J K)
    (u : Int) (eq : K.sum - J.sum = 2*u) : More (data X T Y R H J K u) :=
  ⟨g.equations u eq,g.TR30 u,g.TY30 u eq,g.XY31 u,g.TR41 u,g.TY41 u eq⟩

theorem Board.more {qs : List Cell} {i j : Nat} {a : Int}
    (b : Board qs i j a) : More (raw qs i j a) :=
  b.grid.more _ (label_difference _ _)

def Raw.E0 (d : Raw) : Int :=
  25308*d.A*d.B*d.U - 11988*d.A*d.D*d.U - 11988*d.A*d.U*d.V - 703*d.B^2*d.D + 703*d.B^2*d.V +
    1406*d.B*d.D^2 - 1406*d.B*d.D*d.S - 380*d.B*d.D*d.U + 1406*d.B*d.S*d.V - 12654*d.B*d.U^2 +
    380*d.B*d.U*d.V - 1406*d.B*d.V^2 + 6184*d.D^3 - 11988*d.D^2*d.S - 7876*d.D^2*d.V - 190*d.D*d.H -
    190*d.D*d.K - 703*d.D*d.R + 12654*d.D*d.S^2 + 6184*d.D*d.U^2 + 380*d.D*d.U*d.V + 7876*d.D*d.V^2
    + 190*d.H*d.V + 190*d.K*d.V + 703*d.R*d.V - 12654*d.S^2*d.V + 11988*d.S*d.V^2 + 5804*d.U^2*d.V -
    380*d.U*d.V^2 - 6184*d.V^3

theorem More.E0 {d : Raw} (q : More d) : d.E0 = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (340:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-3230*(333*d.A - 10*d.D + 10*d.V))*d.XR20 +
        (629*(171*d.B - 352*d.D + 171*d.S + 28*d.V))*d.XY21 +
        (-629*(171*d.B + 28*d.D + 171*d.S - 352*d.V))*d.TY20 +
        (3230*(d.D - d.V))*d.FL20 +
        (2109)*d.TY30 +
        (-2109)*d.XY31 +
        (2109)*d.TR30 +
        (-2109)*d.XR31 := by
        unfold Raw.E0 Raw.XR20 Raw.XY21 Raw.TY20 Raw.FL20 Raw.TY30 Raw.XY31 Raw.TR30 Raw.XR31
        int_ring
    _ = 0 := by rw [q.c,q.a,q.b,q.e,q.ty,q.xy,q.tr,q.g]; simp

def Raw.E1 (d : Raw) : Int :=
  146927*d.B^2 - 143412*d.B*d.D + 16872*d.B*d.S - 4560*d.B*d.U - 151848*d.B*d.V + 6054*d.D^2 -
    15984*d.D*d.S + 139536*d.D*d.V + 1938*d.H - 2280*d.K + 2280*d.U^2 + 4560*d.U*d.V + 2280*d.V^2

theorem More.E1 {d : Raw} (q : More d) : d.U * d.E1 = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (-2040:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (59755)*d.FL31 +
        (-130055)*d.TY31 +
        (-80142)*d.XR30 +
        (9690*(7733*d.B - 7030*d.D + 185*d.S - 240*d.U - 444*d.V))*d.XR20 +
        (313242*d.U)*d.XY21 +
        (-969*(185*d.A - 204*d.U))*d.FL20 +
        (35853*(185*d.A - 204*d.U))*d.TY20 := by
        unfold Raw.E1 Raw.FL31 Raw.TY31 Raw.XR30 Raw.XR20 Raw.XY21 Raw.FL20 Raw.TY20
        int_ring
    _ = 0 := by rw [q.i,q.h,q.f,q.c,q.a,q.e,q.b]; simp

def Raw.E2 (d : Raw) : Int :=
  63270*d.A^2 - 66600*d.A*d.U + 76627*d.B^2 - 73112*d.B*d.D + 9842*d.B*d.S - 6460*d.B*d.U -
    81548*d.B*d.V + 36974*d.D^2 - 75924*d.D*d.S + 71136*d.D*d.V + 988*d.H - 3230*d.K - 3515*d.R +
    66600*d.S*d.V + 36530*d.U^2 + 6460*d.U*d.V - 30070*d.V^2

theorem More.E2 {d : Raw} (q : More d) : d.U*(19*d.B - 18*d.D) * d.E2 = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (-340:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (200355)*d.TR41 +
        (-200355*d.A)*d.TR30 +
        (-10545*(19*d.B - 18*d.D))*d.TY31 +
        (-80142*(19*d.B - 18*d.D))*d.XR30 +
        (3230*(19*d.B - 18*d.D)*(2109*d.B - 1665*d.S - 170*d.U - 222*d.V))*d.XR20 +
        (23902*d.U*(19*d.B - 18*d.D))*d.XY21 +
        (629*(855*d.A - 1888*d.U)*(19*d.B - 18*d.D))*d.TY20 +
        (16796*d.U*(19*d.B - 18*d.D))*d.FL20 := by
        unfold Raw.E2 Raw.TR41 Raw.TR30 Raw.TY31 Raw.XR30 Raw.XR20 Raw.XY21 Raw.TY20 Raw.FL20
        int_ring
    _ = 0 := by rw [q.tr4,q.tr,q.h,q.f,q.c,q.a,q.b,q.e]; simp

def Raw.E4 (d : Raw) : Int :=
  (d.A - d.S - d.U + d.V)*(d.A + d.S - d.U - d.V)

theorem More.E4 {d : Raw} (q : More d) : d.U*(19*d.B - 18*d.V) * d.E4 = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (-2040:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (19)*d.TY41 +
        (-19*d.A + 18*d.U)*d.TY30 +
        (-19*d.S + 18*d.V)*d.TY31 +
        (255*(19*d.A^2 - 36*d.A*d.U - 19*d.S^2 + 36*d.S*d.V - 19*d.T + 18*d.U^2 - 18*d.V^2 + 19*d.Y))*d.XR20 +
        (51*(19*d.A*d.S - 18*d.A*d.V - 20*d.B*d.U - 18*d.S*d.U + 36*d.U*d.V))*d.TY20 := by
        unfold Raw.E4 Raw.TY41 Raw.TY30 Raw.TY31 Raw.XR20 Raw.TY20
        int_ring
    _ = 0 := by rw [q.ty4,q.ty,q.h,q.c,q.b]; simp

end Queen75.Rect39
