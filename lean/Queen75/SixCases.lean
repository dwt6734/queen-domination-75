import Queen75.DoubleApply
import Queen75.DoubleTable

/-! # Three exclusions for arbitrary 38-queen placements -/
namespace Queen75

theorem no_double_twenty {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (len : qs.length = 38)
    (x : vc qs 0 = 20 ∨ vc qs 1 = 20) (y : vr qs 0 = 20 ∨ vr qs 1 = 20) : False :=
  Double.exclusion Double.all_checked ok dom len x y

theorem exclude_double_twenty (s t : Nat) : ExcludePattern ((20,s),(20,t)) := by
  intro qs ok len hp dom
  simp only [profile,sizes,Prod.mk.injEq] at hp
  exact no_double_twenty ok dom len (by omega) (by omega)

def six : List Pattern :=
  [((20,19),(19,18)), ((19,19),(19,19)), ((20,18),(19,18)),
   ((19,19),(19,18)), ((20,17),(19,18)), ((19,18),(19,18))]

theorem nine_or_double (p : Pattern) (h : p ∈ nine) :
    p ∈ six ∨ ∃ x y, p = ((20,x),(20,y)) := by
  simp only [nine,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; decide
  · exact .inr ⟨18,18,rfl⟩
  · left; decide
  · exact .inr ⟨18,17,rfl⟩
  · left; decide
  · left; decide
  · exact .inr ⟨17,17,rfl⟩
  · left; decide
  · left; decide

theorem six_cases {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (len : qs.length = 38) :
    profile qs ∈ six ∨ (profile qs).swap ∈ six := by
  have f {ts : List Cell} (l : Legal 75 ts) (d : Dominates 75 ts) (n : ts.length = 38)
      (h : profile ts ∈ nine) : profile ts ∈ six := by
    rcases nine_or_double _ h with u|⟨x,y,e⟩
    · exact u
    exact (exclude_double_twenty x y ts l n e d).elim
  rcases nine_cases ok dom len with h|h
  · exact .inl (f ok dom len h)
  · obtain ⟨l,d⟩ := transpose_board ok dom
    rw [← profile_swap] at h ⊢
    exact .inr (f l d (by simp [len]) h)

theorem exact_iff_six : IsDominationNumber 75 39 ↔ ∀ p ∈ six, ExcludePattern p := by
  constructor
  · intro h p hp
    have u : six ⊆ nine := by
      intro q hq
      simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact exact_iff_nine.mp h p (u hp)
  · intro f
    apply exact_iff_nine.mpr
    intro p hp
    rcases nine_or_double _ hp with h|⟨x,y,rfl⟩
    · exact f p h
    exact exclude_double_twenty x y

end Queen75
