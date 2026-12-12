import Queen75.SixCases
import Queen75.Eq19End
import Queen75.Rect39End
import Queen75.ThirdMEnd

/-! # All profiles except the final two -/
namespace Queen75

def lastTwo : List Pattern := [((19,19),(19,18)), ((19,18),(19,18))]

theorem remaining_two (p : Pattern) (m : p ∈ six) : p ∈ lastTwo ∨ ExcludePattern p := by
  simp only [six,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr Rect39.exclude
  · exact .inr Eq19.exclude
  · exact .inr Third.exclusions.2
  · left; decide
  · exact .inr Third.exclusions.1
  · left; decide

theorem last_two_cases {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length=38) : profile qs ∈ lastTwo ∨ (profile qs).swap ∈ lastTwo := by
  rcases six_cases ok dom hk with h|h
  · exact .inl ((remaining_two _ h).resolve_right (fun k => k qs ok hk rfl dom))
  · obtain ⟨o,d⟩ := transpose_board ok dom
    exact .inr ((remaining_two _ h).resolve_right (fun k =>
      k _ o (by simp [hk]) (profile_swap qs) d))

theorem exact_iff_last_two : IsDominationNumber 75 39 ↔ ∀ p ∈ lastTwo, ExcludePattern p := by
  rw [exact_iff_six]
  constructor
  · intro f p hp
    simp only [lastTwo,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact f _ (by decide)
  · intro f p hp
    exact (remaining_two p hp).elim (f p) id

end Queen75
