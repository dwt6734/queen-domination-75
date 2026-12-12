import Queen75.NineCases
import Queen75.Eq19Completion

namespace Queen75.Eq19

private theorem swapped (qs : List Cell) :
    (cellGroup (qs.map Prod.swap) 0 1).length = (cellGroup qs 1 0).length := by
  simp [cellGroup,List.filter_map,Function.comp_def,Bool.and_comm]

theorem orient {qs : List Cell} (ok : Legal 75 qs) (hk : qs.length = 38)
    (hp : profile qs = ((19,19),(19,19))) (dom : Dominates 75 qs) :
    Board qs ∨ Board (qs.map Prod.swap) := by
  simp only [profile,sizes,Prod.mk.injEq] at hp
  have x₀ : vc qs 0 = 19 := by omega
  have x₁ : vc qs 1 = 19 := by omega
  have y₀ : vr qs 0 = 19 := by omega
  have y₁ : vr qs 1 = 19 := by omega
  obtain ⟨_,_,⟨g,_⟩|⟨_,g⟩⟩ := groups ok dom hk x₀ x₁ y₀ y₁
  · exact .inl (of_oriented ok dom hk x₀ x₁ y₀ y₁ g)
  obtain ⟨ok',dom'⟩ := transpose_board ok dom
  refine .inr (of_oriented ok' dom' (by simp [hk]) ?_ ?_ ?_ ?_ ((swapped qs).trans g))
  · simpa [vc,vr,Function.comp_def] using y₀
  · simpa [vc,vr,Function.comp_def] using y₁
  · simpa [vc,vr,Function.comp_def] using x₀
  · simpa [vc,vr,Function.comp_def] using x₁

theorem reduction : ExcludePattern ((19,19),(19,19)) ↔
    ∀ qs, Board qs → ∀ p₀ p₁ q d₀ d₁ e, ¬ Common qs p₀ p₁ q d₀ d₁ e := by
  constructor
  · intro ex qs h _ _ _ _ _ _ _
    apply ex qs h.legal h.length _ h.dominates
    have x₀ : vc qs 0 = 19 := h.x 0 (by decide)
    have x₁ : vc qs 1 = 19 := h.x 1 (by decide)
    have y₀ : vr qs 0 = 19 := h.y 0 (by decide)
    have y₁ : vr qs 1 = 19 := h.y 1 (by decide)
    simp [profile,sizes,x₀,x₁,y₀,y₁]
  · intro f qs ok hk hp dom
    have bad {ts} (h : Board ts) : False := by
      obtain ⟨p₀,p₁,q,d₀,d₁,e,m⟩ := h.common
      exact f ts h _ _ _ _ _ _ m
    exact (orient ok hk hp dom).elim bad bad

end Queen75.Eq19
