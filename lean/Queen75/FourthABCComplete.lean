import Queen75.FourthABCData24
import Queen75.FourthABCData26
import Queen75.FourthABCData28
import Queen75.FourthABCData30
import Queen75.FourthABCData32
import Queen75.FourthABCData34
import Queen75.FourthABCData36

namespace Queen75.FourthLP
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

end Queen75.FourthLP

