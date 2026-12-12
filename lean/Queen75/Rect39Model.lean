import Queen75.Rect39Project

/-!
# Second powers on the aligned grid

The first four interpolation equations and the two cubic residuals
determine all second powers in terms of A, C, U and the label energy H.
The fourth-order projection then restricts that last energy.
-/
namespace Queen75.Rect39
open Queen75.Even (sq)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def Series.toRaw (d : Series) : Raw :=
  ⟨d.A,-d.C,0,0,d.U,d.A-d.C-d.U,d.X,d.T,d.Y,d.R,d.H,d.J,d.K,d.t,d.y,d.r,d.h,d.j,d.k⟩

private theorem derive {d : Series} (q : More d.toRaw) (n : d.U ≠ 0)
    (v : d.A-d.C-d.U ≠ 0) : Quadratic d := by
  have a : -19*(d.C^2 - d.X + d.Y)=0 := by
    rw [← q.a]; simp only [Raw.XY21,Series.toRaw]; int_ring
  have b : -d.A^2 + d.C^2 + 19*d.T - 19*d.Y=0 := by
    rw [← q.b]; simp only [Raw.TY20,Series.toRaw]; int_ring
  have c : 4*d.A*d.U - 4*d.C*d.U + d.J - d.K - 4*d.U^2=0 := by
    rw [← q.c]; simp only [Raw.XR20,Series.toRaw]; int_ring
  have e : -17*d.A^2 - 40*d.A*d.C - 40*d.A*d.U + 20*d.C^2 + 40*d.C*d.U -
      20*d.H - 10*d.J - 10*d.K - 740*d.R + 703*d.T + 40*d.U^2 + 703*d.X - 740*d.Y=0 := by
    rw [← q.e]; simp only [Raw.FL20,Series.toRaw]; int_ring
  have f : 114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)=0 := by
    have z : d.toRaw.E1=0 := (Int.mul_eq_zero.mp q.E1).resolve_left n
    rw [← z]; simp only [Raw.E1,Series.toRaw]; int_ring
  have h : (d.A-d.C-d.U)*(-6184*d.A^2 + 380*d.A*d.C - 6850*d.C^2 +
      190*d.H + 190*d.K + 703*d.R)=0 := by
    rw [← q.E0]; simp only [Raw.E0,Series.toRaw]; int_ring
  have r := (Int.mul_eq_zero.mp h).resolve_left v
  constructor
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (333:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-370)*(-19*(d.C^2 - d.X + d.Y)) +
          (-7030)*(-d.A^2 + d.C^2 + 19*d.T - 19*d.Y) +
          (1900)*(4*d.A*d.U - 4*d.C*d.U + d.J - d.K - 4*d.U^2) +
          (190)*(-17*d.A^2 - 40*d.A*d.C - 40*d.A*d.U + 20*d.C^2 + 40*d.C*d.U -
      20*d.H - 10*d.J - 10*d.K - 740*d.R + 703*d.T + 40*d.U^2 + 703*d.X - 740*d.Y) +
          (15)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) +
          (200)*(-6184*d.A^2 + 380*d.A*d.C - 6850*d.C^2 + 190*d.H + 190*d.K + 703*d.R) := by int_ring
      _ = 0 := by rw [a,b,c,e,f,r]; rfl
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (333:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-7030)*(-19*(d.C^2 - d.X + d.Y)) +
          (-370)*(-d.A^2 + d.C^2 + 19*d.T - 19*d.Y) +
          (1900)*(4*d.A*d.U - 4*d.C*d.U + d.J - d.K - 4*d.U^2) +
          (190)*(-17*d.A^2 - 40*d.A*d.C - 40*d.A*d.U + 20*d.C^2 + 40*d.C*d.U -
      20*d.H - 10*d.J - 10*d.K - 740*d.R + 703*d.T + 40*d.U^2 + 703*d.X - 740*d.Y) +
          (15)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) +
          (200)*(-6184*d.A^2 + 380*d.A*d.C - 6850*d.C^2 + 190*d.H + 190*d.K + 703*d.R) := by int_ring
      _ = 0 := by rw [a,b,c,e,f,r]; rfl
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (333:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-7030)*(-19*(d.C^2 - d.X + d.Y)) +
          (-7030)*(-d.A^2 + d.C^2 + 19*d.T - 19*d.Y) +
          (1900)*(4*d.A*d.U - 4*d.C*d.U + d.J - d.K - 4*d.U^2) +
          (190)*(-17*d.A^2 - 40*d.A*d.C - 40*d.A*d.U + 20*d.C^2 + 40*d.C*d.U -
      20*d.H - 10*d.J - 10*d.K - 740*d.R + 703*d.T + 40*d.U^2 + 703*d.X - 740*d.Y) +
          (15)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) +
          (200)*(-6184*d.A^2 + 380*d.A*d.C - 6850*d.C^2 + 190*d.H + 190*d.K + 703*d.R) := by int_ring
      _ = 0 := by rw [a,b,c,e,f,r]; rfl
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (111:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (5)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) +
          (60)*(-6184*d.A^2 + 380*d.A*d.C - 6850*d.C^2 + 190*d.H + 190*d.K + 703*d.R) := by int_ring
      _ = 0 := by rw [f,r]; rfl
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (6:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (2280)*(4*d.A*d.U - 4*d.C*d.U + d.J - d.K - 4*d.U^2) +
          (-1)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) := by int_ring
      _ = 0 := by rw [c,f]; rfl
  · apply Int.sub_eq_zero.mp
    apply Int.eq_of_mul_eq_mul_left (show (6:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-1)*(114*(20*d.A^2 - 40*d.A*d.C + 20*d.C^2 + 17*d.H - 20*d.K)) := by int_ring
      _ = 0 := by rw [f]; rfl

variable {X T Y R H J K : List Int} {u : Int}

theorem Centred.quadratic (g : Centred X T Y R H J K u) : Quadratic (series X T Y R H J K u) := by
  have q := g.toGrid.more u (by rw [g.js,g.ks]; omega)
  have h : (series X T Y R H J K u).toRaw = data X T Y R H J K u := by
    simp only [series,Series.toRaw,data,Int.neg_neg,g.r0,g.h0,g.js]
    congr 1 <;> omega
  apply derive
  · rwa [h]
  · exact g.nz
  · simp only [series,Int.sub_neg]; exact g.vne

private theorem divide {x h : Int} (eq : 19*h=120*x^2) : ∃ d : Int, x=19*d ∧ h=2280*d^2 := by
  have r : x%19=0 := by
    have tbl : (List.range 19).all (fun i => decide (((i:Int)*i)%19=0 → (i:Int)=0)) = true :=
      by decide +kernel
    have f := of_decide_eq_true (List.all_eq_true.mp tbl (x%19).toNat
      (List.mem_range.mpr (by omega)))
    rw [show ((x%19).toNat:Int)=x%19 by omega] at f
    apply f
    rw [← Int.mul_emod]
    have : x^2 = x*x := by int_ring
    omega
  have h' : x=19*(x/19) := by omega
  refine ⟨x/19,h',?_⟩
  rw [h',show 120*(19*(x/19))^2=19*(2280*(x/19)^2) by int_ring] at eq
  omega

/-- An integral progression step is forced at the level of second
powers. This conclusion does not identify the actual label lists. -/
theorem Centred.step (g : Centred X T Y R H J K u) :
    ∃ d : Int, (T.sum-(-Y.sum)=19*d ∨ T.sum+(-Y.sum)=19*d) ∧ sq H=2280*d^2 := by
  rcases g.quadratic.pair g.residual with h|h
  · obtain ⟨d,e,s⟩ := divide h
    exact ⟨d,.inl e,s⟩
  · obtain ⟨d,e,s⟩ := divide h
    exact ⟨d,.inr e,s⟩

theorem Centred.total (g : Centred X T Y R H J K u) :
    10*(2*(sq X + sq T + sq Y + sq R + sq H) + sq J + sq K) =
      10*(76*T.sum^2 + 80*(-Y.sum)^2 - 4*T.sum*(-Y.sum) - 4*T.sum*u +
      4*(-Y.sum)*u + 4*u^2) - 3*sq H := by
  obtain ⟨x,t,y,r,j,k⟩ := g.quadratic
  simp only [series] at x t y r j k
  apply Int.eq_of_mul_eq_mul_left (show (38:Int) ≠ 0 by decide)
  calc
    _ = 2*(380*sq X + 380*sq T + 380*sq Y + 380*sq R + 380*sq H) +
          380*sq J + 380*sq K := by int_ring
    _ = _ := by rw [x,t,y,r,j,k]; int_ring

end Queen75.Rect39
