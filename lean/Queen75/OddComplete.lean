import Queen75.OddData23
import Queen75.OddData25
import Queen75.OddData27
import Queen75.OddData29
import Queen75.OddData31
import Queen75.OddData33
import Queen75.OddData35

import Queen75.OddData37

namespace Queen75.OddLP
open Queen75.Large

theorem complete : ∀ a ∈ oddEnds, Complete a := by
  intro a ha
  simp only [oddEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact complete23
  · exact complete25
  · exact complete27
  · exact complete29
  · exact complete31
  · exact complete33
  · exact complete35
  · exact complete37

end Queen75.OddLP

