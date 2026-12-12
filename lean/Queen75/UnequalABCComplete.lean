import Queen75.UnequalABCData24
import Queen75.UnequalABCData26
import Queen75.UnequalABCData28
import Queen75.UnequalABCData30
import Queen75.UnequalABCData32
import Queen75.UnequalABCData34
import Queen75.UnequalABCData36

namespace Queen75.FourthLP.Restricted
open Queen75.Large

theorem complete : ∀ a ∈ bandEnds, Complete a := by
  intro a ha
  simp only [bandEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact complete24
  · exact complete26
  · exact complete28
  · exact complete30
  · exact complete32
  · exact complete34
  · exact complete36

end Queen75.FourthLP.Restricted

