import Queen75.FortyLocal
import Queen75.FortyMoment

/-!
# Elimination of the second moment of the other label set

All row and label coordinates in Config have been shifted by -q.
The variable u is the excess of the second label sum over the sum
of the nineteen rows. Multiplying the energy bound by 20 clears
all denominators.
-/
namespace Queen75.Forty
open Queen75.Even (sq)

def K (nz nw h nt hs ts u q : Int) : Int :=
  3*nz + 723*nw + 720*h*h - 720*nt -
  740*((hs+u-ts)*(hs+u-ts)) + 20*((hs+u-h)*(hs+u-h)) -
  20*(70300+75*(q*q))

theorem Config.bounds {Z W R T H J : List Int} {h q : Int} (c : Config Z W R T H J h q) :
    ∃ u : Int, u=J.sum+h ∧ 19 * sq W = 19 * sq Z + 20*(u*u-h*h) ∧
    75*q = 2*h - H.sum-u-T.sum ∧
    0 ≤ K (sq Z) (sq W) h (sq T) H.sum T.sum u q := by
  have sr := Even.perm_sum c.lifted
  rw [List.sum_cons,c.sumZ] at sr
  have sr2 : sq Z = sq (h::R) := Even.perm_sum (c.lifted.map _)
  change sq Z = h*h + sq R at sr2
  have tot := c.total
  refine ⟨J.sum+h,rfl,?_,by omega,?_⟩
  · have e := c.local_eq
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at e
    exact e
  have eq := c.moment
  have e₁ : H.sum+J.sum-(R.sum+T.sum) = H.sum+(J.sum+h)-T.sum := by omega
  have e₂ : H.sum+(J.sum+h)-h=H.sum+J.sum := by omega
  rw [e₁] at eq
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at eq
  have bd := c.lower
  unfold K
  rw [e₂,Int.mul_assoc 720 h]
  omega

end Queen75.Forty
