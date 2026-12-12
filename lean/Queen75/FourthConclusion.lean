import Queen75.FourthABCApply
import Queen75.FourthCommon

/-!
# Combined obstruction for the two large central vacancy cases

The common labels give a contradiction directly. The remaining
configurations have two entries of residue 2 in each direction.
The exceptional certificates treat those entries without requiring
that the differences and sums have the same absolute values.
-/
namespace Queen75.Large
open Queen75.Four

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.of_complete (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) (all : ∀ r ∈ bandEnds, FourthLP.Complete r) :
    False := by
  have := sp.ax
  have := sp.by'
  have := h.parity
  exact FourthLP.impossible sel ok len (p:=p) (q:=q) (by omega) (by omega) all
    (h.exceptional sel sp cap ok len) (fun _ _ _ _ => FourthLP.nine_extras sel sp h)

theorem Ten.of_complete (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) (all : ∀ r ∈ bandEnds, FourthLP.Complete r) :
    False := by
  have := sp.ax
  have := sp.by'
  have := h.parity
  exact FourthLP.impossible sel ok len (p:=p) (q:=q) (by omega) (by omega) all
    (h.exceptional sel sp cap ok len) (fun _ _ _ _ => FourthLP.ten_extras sel sp h)

end Queen75.Large
