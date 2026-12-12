import Queen75.AAxis
import Queen75.AInside
import Queen75.AHoles
import Queen75.AChanges
import Queen75.APos
import Queen75.AZero

/-!
# Proposition A. Thirty-seven centred even--even queens

This file combines the list lemmas and the two cases of the exceptional
queen. Its final theorem takes only the original board hypotheses.
-/
namespace Queen75
namespace Even

/-- All auxiliary interval and multiplicity statements used in A.4--A.5. -/
theorem interval_laws : Laws :=
  ⟨holes, unique, exactCore, exactExtra, single, double⟩

/-- No normalised system of the four core lists is feasible. -/
theorem no_reduced {L e f : Int} {x y t v : List Int}
    (h : Reduced L e f x y t v) : False := by
  have hs := shape_of_reduced h interval_laws
  by_cases hf : 0 < f
  · exact pos_impossible hs hf
  · exact zero_impossible hs (by have := h.fp; omega)

/-- The centred statement permits repetitions of squares. -/
theorem no_core {qs : List Point} {q : Point} (hb : InBoard (q :: qs))
    (hf : Full (q :: qs)) (hc : Core qs) (hlen : qs.length = 37) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := core_reduction hb hf hc hlen
  exact no_reduced h

end Even

/-- Proposition A in zero-based board coordinates. The first queen may
    be anywhere. Every other queen is even--even after centring. -/
theorem no_even_core {qs : List Cell} {q : Cell} (hb : Legal 75 (q::qs))
    (hf : Dominates 75 (q::qs)) (hlen : qs.length = 37)
    (hc : Even.Core (qs.map Even.centre)) : False := by
  exact Even.no_core (q := Even.centre q) (Even.centre_board hb)
    (Even.centre_full hf) hc (by simp [hlen])

end Queen75
