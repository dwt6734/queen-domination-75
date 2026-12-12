import Queen75.FullSymmetry
import Queen75.RowMirror
import Queen75.GapRestriction
import Queen75.GapEnd

/-!
# The full rectangle must have two classes of 19 rows

A common reflection of the rows follows from a single row class
of size 20. This avoids any asymmetric rectangle classification in
that case. In the two possible nonintegral gap cases the outermost
row would have to be free. Its radius contradicts the column span.
-/
namespace Queen75.Full
open Queen75.Imbalance
variable {qs : List Cell} {r : List Int} {h v : Int}

theorem Data.asymmetry (d : Data qs r h v) (ok : Legal 75 qs) :
    ¬ Symmetric (centred (rows qs) v) ∧
    ¬ Symmetric (centred (diff qs) (v-19*h)) := by
  have ns : ¬ Symmetric (centred (rows qs) v) := by
    intro sy
    have zero := d.v_zero sy
    subst v
    obtain ⟨A,B,w⟩ := d.shape sy (d.labels_of_rows sy)
    exact gap_end d ok w d.symmetry.2.1 (gap_restriction d ok w)
  exact ⟨ns, fun sd => ns (d.rows_of_labels sd)⟩

theorem Data.no_twenty_rows (d : Data qs r h v) (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (bal : Balanced19 qs) (j : Nat) : vr qs j ≠ 20 := by
  intro hj
  obtain ⟨rfl,mirror⟩ := d.row_mirror dom bal j hj
  apply (d.asymmetry ok).2
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  apply d.symmetry.2.1.symm.subset
  exact List.mem_map.mpr ⟨-z,(mirror z).mp hz,by omega⟩

theorem Data.only_split (d : Data qs r h v) (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (bal : Balanced19 qs) :
    vc qs 0 = 20 ∧ vc qs 1 = 20 ∧ vr qs 0 = 19 ∧ vr qs 1 = 19 ∧
    h%2 = 0 ∧ v%2 = 1 := by
  obtain ⟨x,y,a|⟨z|z,_⟩⟩ := d.parity dom bal
  · exact ⟨x,y,a⟩
  · exact False.elim (d.no_twenty_rows ok dom bal 0 z)
  · exact False.elim (d.no_twenty_rows ok dom bal 1 z)

end Queen75.Full
