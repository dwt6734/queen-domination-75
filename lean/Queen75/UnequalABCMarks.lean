import Queen75.FourthABCMarks
import Queen75.UnequalABCCheck

namespace Queen75.FourthLP.Restricted

theorem marks_ok {a : Nat} {ms : List Mark}
    (cert : ms.map normalizeMark = needed true a) : allMarks a ms = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro x px
  apply List.all_eq_true.mpr
  intro y py
  simpa only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.and_eq_true,beq_iff_eq,or_assoc,Bool.true_eq,true_and]
    using lookup cert hn px py

end Queen75.FourthLP.Restricted

