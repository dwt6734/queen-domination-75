import Queen75.FourthCore
import Queen75.FourthLabels

/-!
# Endpoint and diagonal restrictions on the selected vacancy grids

For either equal-count branch the two 19-element vacancy sets are
one-point deletions of a common signed progression. The selected
diagonal lists have seventeen prescribed entries and two more each.
The additional entries are allowed to repeat.
-/
namespace Queen75.Large
open Queen75.Four Paired

def bandEnds : List Nat := [24,26,28,30,32,34,36]

def Band (qs : List Cell) (i j : Nat) (p q : Int) : Prop :=
  ∃ A ∈ bandEnds, Vacancies qs i j p q A ∧
    ∃ d₁ d₂ s₁ s₂ : Int,
      (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]) ∧
      (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂])

private theorem extend {l : List Int} (m : kernelLabels ⊆ l) (len : l.length = 19) :
    ∃ a b, l.Perm (kernelLabels ++ [a,b]) := by
  obtain ⟨u,h⟩ := Even.extraction _ _ (show kernelLabels.Nodup by decide) m
  have n := h.length_eq
  rw [List.length_append,len,show kernelLabels.length = 17 by rfl] at n
  match u with
  | [a,b] => exact ⟨a,b,h⟩
  | [] | [_] | _::_::_::_ => simp only [List.length_cons,List.length_nil] at n; omega

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.small_labels (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    SmallLabels qs p q := by
  obtain ⟨ws,vs,row,r,u,l,x,y⟩ := h.regular sel sp cap
  obtain ⟨g,n,c⟩ := Nine.partial sel a b p q r u x y
  obtain ⟨dl,sl⟩ := h.mixed_size sel sp
  obtain ⟨d,s⟩ := c.force_core row dl sl
  exact nine_labels l (h.data.agree.symm.trans l) d s

theorem Ten.small_labels (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    SmallLabels qs p q := by
  obtain ⟨ws,vs,row,r,u,l,x,y⟩ := h.regular sel sp cap
  obtain ⟨g,n,c⟩ := Ten.partial sel sp p q r u x y
  obtain ⟨dl,sl⟩ := h.main_size sel sp
  obtain ⟨d,s⟩ := c.force_core row dl sl
  exact ten_labels l (h.data.agree.symm.trans l) d s

theorem band_of_labels (sel : SelectedGrid qs i j) (pi : (p-i)%2=0)
    (shape : ∃ A ∈ endpoints, Vacancies qs i j p q A)
    (labels : SmallLabels qs p q) : Band qs i j p q := by
  obtain ⟨A,e,v⟩ := shape
  change A ∈ 22 :: bandEnds at e
  rcases List.mem_cons.mp e with rfl|m
  · exact (no_twenty_two sel pi labels v).elim
  obtain ⟨d₁,d₂,d⟩ := extend labels.1 (by simp [diffAll,sub,(colour_sizes sel).2])
  obtain ⟨s₁,s₂,s⟩ := extend labels.2 (by simp [sumAll,sub,(colour_sizes sel).2])
  exact ⟨A,m,v,d₁,d₂,s₁,s₂,d,s⟩

theorem Nine.band (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    Band qs i j p q := by
  have := sp.ax
  have := h.parity
  exact band_of_labels sel (by omega) (h.shape sel sp cap) (h.small_labels sel sp cap)

theorem Ten.band (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    Band qs i j p q := by
  have := sp.ax
  have := h.parity
  exact band_of_labels sel (by omega) (h.shape sel sp cap) (h.small_labels sel sp cap)

end Queen75.Large
