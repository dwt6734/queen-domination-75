import Queen75.Rect39Eqs

/-!
# The three factors in the nonzero branch (II.23)

The certificate below is a direct combination of nine interpolation
rows in the original integral row coordinates. It does not require
division by the second-colour sum, or any assumption about C.
-/
namespace Queen75.Rect39
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000

structure Equations (d : Raw) : Prop where
  a : d.XY21 = 0
  b : d.TY20 = 0
  c : d.XR20 = 0
  e : d.FL20 = 0
  f : d.XR30 = 0
  g : d.XR31 = 0
  h : d.TY31 = 0
  i : d.FL31 = 0
  k : d.XR42 = 0

theorem Grid.equations {X T Y R H J K : List Int} (g : Grid X T Y R H J K)
    (u : Int) (eq : K.sum - J.sum = 2*u) : Equations (data X T Y R H J K u) :=
  ⟨g.XY21 u,g.TY20 u eq,g.XR20 u eq,g.FL20 u eq,g.XR30 u eq,
    g.XR31 u eq,g.TY31 u eq,g.FL31 u eq,g.XR42 u eq⟩

theorem Equations.factor {d : Raw} (q : Equations d) :
    d.U * (19*d.B-18*d.D) * (19*d.B-18*d.V) * (19*d.B+18*d.D-36*d.S) = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (-2040:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = 6498*d.XR42 + 6156*d.U*d.XR31 +
        9690*(532*d.B^2 - 722*d.B*d.D + 19*d.B*d.S - 342*d.B*d.V + 684*d.D*d.V +
          171*d.R - 18*d.S*d.V + 162*d.U^2 - 162*d.V^2 - 171*d.X)*d.XR20 +
        (19*d.B-18*d.V)*(2166*d.XR30 + 3774*d.U*d.XY21 + 323*d.FL31 -
          703*d.TY31 - 969*d.A*d.FL20 + 35853*d.A*d.TY20) := by
        unfold Raw.XR42 Raw.XR31 Raw.XR20 Raw.XR30 Raw.XY21 Raw.FL31 Raw.TY31 Raw.FL20 Raw.TY20
        int_ring
    _ = 0 := by rw [q.a,q.b,q.c,q.e,q.f,q.g,q.h,q.i,q.k]; simp

theorem Equations.branch {d : Raw} (q : Equations d) (ne : d.U ≠ 0) :
    19*d.B = 18*d.D ∨ 19*d.B = 18*d.V ∨ 19*d.B + 18*d.D = 36*d.S := by
  have := q.factor
  simp only [Int.mul_eq_zero] at this
  omega

variable {qs : List Cell} {i j : Nat} {a : Int}

def raw (qs : List Cell) (i j : Nat) (a : Int) :=
  data (X qs i a) (T qs i a) (Y qs j) (R qs j)
    (H qs i j a) (J qs i j a) (K qs i j a) (U qs i j a)

theorem Board.equations (b : Board qs i j a) : Equations (raw qs i j a) :=
  b.grid.equations _ (label_difference _ _)

theorem Board.branches (b : Board qs i j a) :
    19*(R qs j).sum = 18*(H qs i j a).sum ∨
    19*(R qs j).sum = 18*((J qs i j a).sum + U qs i j a) ∨
    19*(R qs j).sum + 18*(H qs i j a).sum = 36*(Y qs j).sum :=
  b.equations.branch b.nonzero

end Queen75.Rect39
