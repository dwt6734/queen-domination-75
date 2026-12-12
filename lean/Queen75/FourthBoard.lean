import Queen75.FourthCentralGrid
import Queen75.FourthOccupancy

/-!
# No central vacancy for the nine-label square

The compact shapes forced by the mixed grid contradict the available
occupied lines. Thus both minor axes are single deletions of the same
ten-point symmetric set, with their original common label list.
-/
namespace Queen75.Large
open Queen75.Four Queen75.Imbalance Queen75.ZI

theorem Nine.noncentral {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q) :
    0 ∉ sub (X qs i a) p ∧ 0 ∉ sub (Y qs j b) q ∧
    ∃ v : List Int, v.Nodup ∧ Symmetric v ∧ v.length = 10 ∧
      Missing (sub (X qs i a) p) v ∧ Missing (sub (Y qs j b) q) v ∧
      Cover v v (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p)) := by
  rcases h.complete.minor with ⟨xp,yp,self⟩|minor
  · obtain ⟨x,y,l,short,mixed⟩ := Central.fixed_grid sel sp h xp yp self
    exact (Central.impossible sel sp h x y l short mixed).elim
  · exact minor

end Queen75.Large
