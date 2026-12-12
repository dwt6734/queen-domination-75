import Queen75.LiftBoard
import Queen75.LiftCount
import Queen75.LiftCover
import Queen75.LiftEnd
import Queen75.LiftEnergy
import Queen75.AbstractBounds

/-!
# Closing the columns under reflection

For 19+19 vacant rows, an axis split of 20+17 or 20+19 cannot
occur. New columns are allowed off the board. The 40-column
alternative uses the abstract quartic obstruction. The odd cases
use an injection of twenty columns into nineteen rows.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Even

theorem Base.fixed {qs : List Cell} {t : Int} (d : Base qs t) :
    t = 0 ∧ (E qs t).length = 38 ∧ (cols qs).length = 38 := by
  rcases d.count_all with ⟨he,r,bt,bt1,lr,sr,lo,hi,e⟩|⟨rfl,odd⟩|fixed
  · exfalso
    have g := d.abstract_grid he (d.meanY he)
    obtain ⟨bv,ey⟩ := d.row_energy he
    apply g.exclude d.v_odd bv ⟨bt,bt1⟩ lr sr ⟨lo,hi⟩ (row_bounds qs)
    have el := d.label_energy.2
    have ex := (perm_moments (splitX qs t)).2
    have er := (perm_moments (splitY qs)).2
    have ej := (perm_moments (splitL qs t)).2
    simp only [Int.mul_assoc] at e ey el ⊢
    omega
  · exact (d.central odd).elim
  · exact fixed

theorem no_lift {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (x20 : vc qs 0=20 ∨ vc qs 1=20)
    (actual : (cols qs).length=37 ∨ (cols qs).length=39) : False := by
  obtain ⟨t,d⟩ := lift_board ok dom hk bal r0 r1 x20 actual
  have := d.fixed.2.2
  omega

end Queen75.Lift
