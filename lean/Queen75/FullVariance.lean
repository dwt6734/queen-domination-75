import Queen75.FullAccounting
import Queen75.OddEnergy
/-!
# Variance and congruence variance_constraints on the two 19-row pieces

The same 20 columns serve the two row pieces with different label
pieces. The two label sums add up to the sum of all vacant rows.
The correction terms in equation (9) therefore agree.
-/
namespace Queen75.Full
open Queen75.Even
variable {qs : List Cell} {r : List Int} {t v : Int}

theorem Data.piece_energy (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) (i j : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    19*sq (pieceX qs t i) =
      19*sq (pieceY qs j) - (pieceY qs j).sum*(pieceY qs j).sum +
      20*(((pieceL qs t ((i+j)%2)).sum - (pieceY qs j).sum) *
        ((pieceL qs t ((i+j)%2)).sum - (pieceY qs j).sum)) := by
  obtain ⟨cover,nx,ny,_,lx,ly,ll,sx⟩ := d.pieces dom b r0 r1 i j hi hj
  exact ZI.odd_energy nx ny cover lx ly ll sx

theorem Data.variance (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) :
    19*sq (pieceY qs 0) - (pieceY qs 0).sum*(pieceY qs 0).sum =
    19*sq (pieceY qs 1) - (pieceY qs 1).sum*(pieceY qs 1).sum := by
  have x := d.piece_energy dom b r0 r1 0 0 (by decide) (by decide)
  have y := d.piece_energy dom b r0 r1 0 1 (by decide) (by decide)
  obtain ⟨a,c,_⟩ := d.accounting
  have eq : (pieceL qs t 1).sum - (pieceY qs 1).sum =
      -((pieceL qs t 0).sum - (pieceY qs 0).sum) := by omega
  rw [show ((0:Int)+1)%2 = 1 by decide,eq,Int.neg_mul_neg] at y
  rw [show ((0:Int)+0)%2 = 0 by decide] at x
  omega

/- Equal squares in the residue field of order 19. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem square19 {x y : Int} (h : (x*x)%19 = (y*y)%19) :
    (x-y)%19 = 0 ∨ (x+y)%19 = 0 := by
  have tbl : (List.range 19).all (fun i => (List.range 19).all (fun j =>
      decide (((i:Int)*i)%19 = ((j:Int)*j)%19 →
        ((i:Int)-j)%19 = 0 ∨ ((i:Int)+j)%19 = 0))) = true := by decide +kernel
  have ti := List.all_eq_true.mp tbl (x%19).toNat (List.mem_range.mpr (by omega))
  have tj := of_decide_eq_true
    (List.all_eq_true.mp ti (y%19).toNat (List.mem_range.mpr (by omega)))
  rw [show ((x%19).toNat:Int)=x%19 by omega,
      show ((y%19).toNat:Int)=y%19 by omega] at tj
  rw [Int.mul_emod,Int.mul_emod y] at h
  have := tj h
  omega

theorem variance_constraints {a b c e v x y z : Int} (s : a+b=v) (t : c+e=v)
    (bv : -18 ≤ v ∧ v ≤ 18) (hv : v%2 = 1)
    (var : 19*y-a*a = 19*z-b*b)
    (energy : 19*x = 19*y-a*a + 20*((c-a)*(c-a))) :
    (19 : Int) ∣ a-b ∧ ((19 : Int) ∣ c ∨ (19 : Int) ∣ e) := by
  have q := square19 (x := a) (y := b) (by omega)
  have p := square19 (x := c-a) (y := a) (by omega)
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

/-- Only one label piece can have sum divisible by 19, since the sum
of both pieces is odd and strictly between -19 and 19. -/
theorem Data.variance_dvd (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) (hv : v%2 = 1) :
    (19 : Int) ∣ (pieceY qs 0).sum - (pieceY qs 1).sum ∧
    ((19 : Int) ∣ (pieceL qs t 0).sum ∨ (19 : Int) ∣ (pieceL qs t 1).sum) := by
  obtain ⟨a,c,_⟩ := d.accounting
  have e := d.piece_energy dom b r0 r1 0 0 (by decide) (by decide)
  rw [show ((0:Int)+0)%2 = 0 by decide] at e
  exact variance_constraints a c d.bv hv (d.variance dom b r0 r1) e

end Queen75.Full
