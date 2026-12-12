import Queen75.TwoRepeats

/-!
# What is left after eliminating three repeated occurrences

Each pair gives the counts of vacant lines of opposite parities
on one axis. The larger count is written first. There is no
realizability claim for any of the nine entries.
-/
namespace Queen75

abbrev Sizes := Nat × Nat
abbrev Pattern := Sizes × Sizes

def sizes (x y : Nat) : Sizes := (max x y,min x y)

def profile (qs : List Cell) : Pattern :=
  (sizes (vc qs 0) (vc qs 1), sizes (vr qs 0) (vr qs 1))

def nine : List Pattern :=
  [((20,19),(19,18)), ((20,18),(20,18)), ((19,19),(19,19)),
   ((20,18),(20,17)), ((20,18),(19,18)), ((19,19),(19,18)),
   ((20,17),(20,17)), ((20,17),(19,18)), ((19,18),(19,18))]

theorem nine_distinct : nine.length = 9 ∧ nine.Nodup := by decide +kernel

private theorem kind37 {x y : Nat} (h : x + y = 37) (u : x ≤ 20) (v : y ≤ 20) :
    (sizes x y = (20,17) ∧ (x=20 ∨ y=20)) ∨
    (sizes x y = (19,18) ∧ ¬ (x=20 ∨ y=20)) := by
  simp only [sizes,Prod.mk.injEq]; omega

private theorem kind38 {x y : Nat} (h : x + y = 38) (u : x ≤ 20) (v : y ≤ 20) :
    (sizes x y = (20,18) ∧ (x=20 ∨ y=20)) ∨
    (sizes x y = (19,19) ∧ ¬ (x=20 ∨ y=20)) := by
  simp only [sizes,Prod.mk.injEq]; omega

theorem Reduced.patterns {qs : List Cell} (h : Reduced qs) :
    profile qs ∈ nine ∨ (profile qs).swap ∈ nine := by
  obtain ⟨⟨_,_,_,u,_,v,_,w,_,y,_⟩,cases⟩ := h
  unfold profile
  unfold has20x has20y at cases
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨b,a,c,_⟩
  · have s : sizes (vc qs 0) (vc qs 1) = (20,19) := by
      unfold nCols at a; simp only [sizes,Prod.mk.injEq]; omega
    obtain ⟨t,_⟩ := (kind37 b w y).resolve_left (fun h => c h.2)
    rw [s,t]
    decide
  · rcases kind38 a u v with ⟨s,hs⟩|⟨s,hs⟩ <;>
      rcases kind38 b w y with ⟨t,ht⟩|⟨t,ht⟩
    · rw [s,t]; decide
    · exact False.elim (ht (c.mp hs))
    · exact False.elim (hs (c.mpr ht))
    · rw [s,t]; decide
  rcases a with a|a
  · rcases kind37 a u v with ⟨s,_⟩|⟨s,_⟩ <;>
      rcases kind37 b w y with ⟨t,_⟩|⟨t,_⟩ <;> rw [s,t] <;> decide
  · rcases kind38 a u v with ⟨s,hs⟩|⟨s,hs⟩ <;>
      rcases kind37 b w y with ⟨t,ht⟩|⟨t,ht⟩
    · rw [s,t]; decide
    · rw [s,t]; decide
    · exact False.elim (hs (c a ht))
    · rw [s,t]; decide

theorem profile_swap (qs : List Cell) : profile (qs.map Prod.swap) = (profile qs).swap := by
  simp [profile,vc,vr,Function.comp_def]

theorem nine_cases {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : profile qs ∈ nine ∨ (profile qs).swap ∈ nine := by
  obtain ⟨ts,alt,_,_,_,red⟩ := orient38 ok dom hk
  have h := red.patterns
  rcases alt with rfl|e
  · exact h
  · rw [e,profile_swap,Prod.swap_swap] at h
    exact h.symm

/-- A separate target for one profile. -/
def ExcludePattern (p : Pattern) : Prop :=
  ∀ qs : List Cell, Legal 75 qs → qs.length = 38 → profile qs = p → ¬ Dominates 75 qs

theorem exact_iff_nine : IsDominationNumber 75 39 ↔ ∀ p ∈ nine, ExcludePattern p := by
  rw [exact_iff_no38]
  constructor
  · intro h _ _ qs ok hk _ dom
    exact h ⟨qs,ok,hk,dom⟩
  · rintro f ⟨qs,ok,hk,dom⟩
    rcases nine_cases ok dom hk with h|h
    · exact f _ h qs ok hk rfl dom
    obtain ⟨ok',dom'⟩ := transpose_board ok dom
    exact f _ h (qs.map Prod.swap) ok' (by simp [hk]) (profile_swap qs) dom'

end Queen75
