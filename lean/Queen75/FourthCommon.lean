import Queen75.Fourth24
import Queen75.FourthLPResult
import Queen75.FourthLPData24_0
import Queen75.FourthLPData24_1
import Queen75.FourthLPData24_2
import Queen75.FourthLPData24_3
import Queen75.FourthLPData26_0
import Queen75.FourthLPData26_1
import Queen75.FourthLPData26_2
import Queen75.FourthLPData26_3
import Queen75.FourthLPData28_0
import Queen75.FourthLPData28_1
import Queen75.FourthLPData28_2
import Queen75.FourthLPData28_3
import Queen75.FourthLPData30_0
import Queen75.FourthLPData30_1
import Queen75.FourthLPData30_2
import Queen75.FourthLPData30_3
import Queen75.FourthLPData32_0
import Queen75.FourthLPData32_1
import Queen75.FourthLPData32_2
import Queen75.FourthLPData32_3
import Queen75.FourthLPData34_0
import Queen75.FourthLPData34_1
import Queen75.FourthLPData34_2
import Queen75.FourthLPData34_3
import Queen75.FourthLPData36_0
import Queen75.FourthLPData36_1
import Queen75.FourthLPData36_2
import Queen75.FourthLPData36_3

/-!
# The common-list branch is impossible

Each outer radius has four checked signed pairs. The orientation
argument accounts for swapping signs, directions and axes.
-/
namespace Queen75.FourthLP
open Queen75.Large

theorem verified : ∀ a ∈ bandEnds, Tests a := by
  intro a ha
  simp only [bandEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨checked24_0,checked24_1,checked24_2,checked24_3⟩
  · exact ⟨checked26_0,checked26_1,checked26_2,checked26_3⟩
  · exact ⟨checked28_0,checked28_1,checked28_2,checked28_3⟩
  · exact ⟨checked30_0,checked30_1,checked30_2,checked30_3⟩
  · exact ⟨checked32_0,checked32_1,checked32_2,checked32_3⟩
  · exact ⟨checked34_0,checked34_1,checked34_2,checked34_3⟩
  · exact ⟨checked36_0,checked36_1,checked36_2,checked36_3⟩

end Queen75.FourthLP

namespace Queen75.Large
open Queen75.Four

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.exceptional (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : ExceptionalBand qs i j p q := by
  have := sp.ax
  have := sp.by'
  have := h.parity
  exact Chart.special sel ok len (by omega) (by omega) FourthLP.verified
    ((h.band sel sp cap).chart sel)

theorem Ten.exceptional (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : ExceptionalBand qs i j p q := by
  have := sp.ax
  have := sp.by'
  have := h.parity
  exact Chart.special sel ok len (by omega) (by omega) FourthLP.verified
    ((h.band sel sp cap).chart sel)

theorem Nine.residual (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : Residual qs i j p q := by
  have := sp.ax
  have := h.parity
  exact (h.exceptional sel sp cap ok len).residual sel (by omega)

theorem Ten.residual (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : Residual qs i j p q := by
  have := sp.ax
  have := h.parity
  exact (h.exceptional sel sp cap ok len).residual sel (by omega)

end Queen75.Large
