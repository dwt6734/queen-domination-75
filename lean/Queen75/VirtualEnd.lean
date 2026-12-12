import Queen75.RowLift
import Queen75.VirtualSum

/-!
# The 40 by 37 obstruction

A twenty-row parity class determines the reflection used in the row
lift. The new row is forced to be its own reflection by the board's
coordinate sum, contradicting the even size of the lifted set.
-/
namespace Queen75.Full
open Queen75.Imbalance

theorem no_virtual_row {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hk : qs.length = 38) (x0 : vc qs 0 = 20) (x1 : vc qs 1 = 20)
    (ny : (rows qs).length = 37) (j : Nat) (hj : vr qs j = 20) : False := by
  obtain ⟨_,qb,_,_,sub,nd,len,sym,_⟩ := row_lift ok dom bal hk x0 x1 ny j hj
  exact virtual_impossible ok hk ny qb sub nd len sym

end Queen75.Full
