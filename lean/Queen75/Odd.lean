import Queen75.EvenBoard

/-!
The odd--odd exception. Core lists D,S are doubled throughout the
implementation. For individual targets and for the exceptional queen,
d,s and delta,sigma denote the half-labels from Appendix A.3.
-/
namespace Queen75.Even

def part (l : List Int) (p : Int) : List Int :=
  l.filter fun x => decide (x % 4 = 2*p)

def Near (d s : List Int) (delta sigma : Int) : Prop :=
  ∀ z w : Int, z%2 ≠ w%2 → z.natAbs+w.natAbs ≤ 37 →
    2*z ∈ d ∨ z = delta ∨ 2*w ∈ s ∨ w = sigma ∨
      z-delta = w-sigma ∨ z-delta = -(w-sigma)

theorem Near.swap {d s : List Int} {delta sigma : Int} (h : Near d s delta sigma) :
    Near s d sigma delta := by
  intro z w hp hb
  have t := h w z (Ne.symm hp) (by omega)
  rcases t with a|a|a|a|a|a
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

private theorem near_of_full {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) (hq : q.1%2 = 1 ∧ q.2%2 = 1) :
    Near (D qs) (S qs) ((q.1-q.2)/2) ((q.1+q.2)/2) := by
  intro z w hp hb
  obtain ⟨p,hl,h⟩ := hf (z+w) (w-z) (by omega) (by omega) (by omega) (by omega)
  rcases List.mem_cons.mp hl with hq'|hl'
  · subst p
    rcases h with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · have := hc p hl'
    rcases h with h|h|h|h
    · omega
    · omega
    · exact Or.inl (List.mem_map.mpr ⟨p,hl',by omega⟩)
    · exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨p,hl',by omega⟩)))

private theorem perm_axes {l : List Int} (h : l.length = 37) (ha : axes ⊆ l) :
    l.Perm axes := by
  obtain ⟨r,hr⟩ := extraction axes l axes_nodup ha
  have := hr.length_eq
  rw [List.length_append,show axes.length = 37 by decide] at this
  have hr0 : r.length = 0 := by omega
  rw [List.eq_nil_of_length_eq_zero hr0,List.append_nil] at hr
  exact hr

private theorem remove_odd {a : Int} {l : List Int} (h : axes ⊆ a :: l)
    (ho : a%2 = 1) : axes ⊆ l := by
  intro x hx
  rcases List.mem_cons.mp (h hx) with he|hl
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    omega
  · exact hl

/-- The coordinate permutations, two zero sums, fixed second moment
    (4) multiplied by four, and the missing-label rule (5). -/
theorem core_moments {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) (hb : InBoard (q :: qs)) (hl : qs.length = 37) :
    (X qs).Perm axes ∧ (Y qs).Perm axes ∧
    (D qs).sum = 0 ∧ (S qs).sum = 0 ∧ sq (D qs) + sq (S qs) = 67488 ∧
    Near (D qs) (S qs) ((q.1-q.2)/2) ((q.1+q.2)/2) := by
  have hq := last_odd hc hf hb hl
  obtain ⟨hx,hy⟩ := filled_axes hc hf
  have hX : (X qs).Perm axes := perm_axes (by simp [X,hl]) (remove_odd hx hq.1)
  have hY : (Y qs).Perm axes := perm_axes (by simp [Y,hl]) (remove_odd hy hq.2)
  obtain ⟨hd,hs,he⟩ := energy qs
  have h0 : axes.sum = 0 := by decide
  have h1 : sq axes = 16872 := by decide
  have h2 : sq (X qs) = sq axes := perm_sum (hX.map _)
  have h3 : sq (Y qs) = sq axes := perm_sum (hY.map _)
  rw [perm_sum hX,perm_sum hY,h0] at hd hs
  exact ⟨hX,hY,by omega,by omega,by omega,near_of_full hc hf hq⟩

private theorem counts {qs : List Point} (hc : Core qs) :
    (part (D qs) 0).length + (part (D qs) 1).length = qs.length ∧
    (part (D qs) 0).length = (part (S qs) 0).length ∧
    (part (D qs) 1).length = (part (S qs) 1).length ∧
    (D qs).sum % 4 = (2*((part (D qs) 1).length:Int)) % 4 := by
  induction qs with
  | nil => decide
  | cons p l ih =>
    have hp := hc p List.mem_cons_self
    have ih' := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    by_cases h : (p.1-p.2)%4 = 0
    · have h' : (p.1+p.2)%4 = 0 := by omega
      simp only [part,D,S,List.map_cons,List.filter_cons,h,h',List.sum_cons,
        decide_eq_true_eq,show (2:Int)*0 = 0 by decide, show (2:Int)*1 = 2 by decide,
        if_true,show ((0:Int)=2) = False by decide,if_false,List.length_cons] at ih' ⊢
      omega
    · have h' : (p.1+p.2)%4 = 2 := by omega
      have he : (p.1-p.2)%4 = 2 := by omega
      simp only [part,D,S,List.map_cons,List.filter_cons,he,h',List.sum_cons,
        decide_eq_true_eq,show (2:Int)*0 = 0 by decide, show (2:Int)*1 = 2 by decide,
        if_true,show ((2:Int)=0) = False by decide,if_false,List.length_cons] at ih' ⊢
      omega

/-- Even half-labels occur an odd number of times in the core,
    and both directions have identical parity profiles. -/
theorem odd_count {qs : List Point} (hc : Core qs) (h : qs.length = 37)
    (hz : (D qs).sum = 0) :
    (part (D qs) 0).length % 2 = 1 ∧
    (part (D qs) 0).length = (part (S qs) 0).length ∧
    (part (D qs) 1).length = (part (S qs) 1).length ∧
    ∀ p : Int, p = 0 ∨ p = 1 →
      (part (D qs) p).length + (part (S qs) (1-p)).length = 37 := by
  obtain ⟨a,b,c,d⟩ := counts hc
  refine ⟨by omega,b,c,?_⟩
  intro p hp
  rcases hp with rfl|rfl
  · change (part (D qs) 0).length + (part (S qs) 1).length = 37
    omega
  · change (part (D qs) 1).length + (part (S qs) 0).length = 37
    omega

private def partners (z : Int) := (List.range (38-z.natAbs)).map fun (i : Nat) =>
  2*(-37+(z.natAbs:Int)+2*(i:Int))

private theorem partners_nodup (z : Int) : (partners z).Nodup := by
  unfold partners List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range

private theorem partners_subset {d s : List Int} {delta sigma z : Int}
    (hn : Near d s delta sigma) (hm : 2*z ∉ d) (hz : z ≠ delta) :
    partners z ⊆ 2*(sigma + z-delta) :: 2*(sigma - z+delta) :: 2*sigma ::
      part s (1-z%2) := by
  intro t ht
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
  have := List.mem_range.mp hi
  let w := -37+(z.natAbs:Int)+2*(i:Int)
  have hw : t = 2*w := he.symm
  have hp : z%2 ≠ w%2 := by unfold w; omega
  have hl : z.natAbs+w.natAbs ≤ 37 := by unfold w; omega
  have h := hn z w hp hl
  simp only [List.mem_cons, part, List.mem_filter,decide_eq_true_eq]
  rcases h with h1|h1|h1|h1|h1|h1
  · contradiction
  · contradiction
  · right; right; right
    exact ⟨hw.symm ▸ h1,by omega⟩
  · right; right; left; omega
  · left; omega
  · right; left; omega

/-- A label two units or more inside its reference radius must occur.
    The length condition is furnished by odd_count. -/
theorem mandatory_interior {d s : List Int} {delta sigma z : Int}
    (hn : Near d s delta sigma)
    (hl : (part d (z%2)).length + (part s (1-z%2)).length = 37)
    (hz : z.natAbs + 3 ≤ (part d (z%2)).length) :
    2*z ∈ d ∨ z = delta := by
  by_cases h₁ : 2*z ∈ d
  · exact Or.inl h₁
  by_cases h₂ : z = delta
  · exact Or.inr h₂
  have h := size (partners_nodup z) (partners_subset hn h₁ h₂)
  simp only [partners,List.length_map,List.length_range,List.length_cons] at h
  omega

/-- If the queen label of this direction is nonzero, both signs
    of the nonzero reference boundary cannot be absent. -/
theorem at_least_one_sign {d s : List Int} {delta sigma z : Int}
    (hn : Near d s delta sigma)
    (hl : (part d (z%2)).length + (part s (1-z%2)).length = 37)
    (hz : z.natAbs + 1 = (part d (z%2)).length)
    (hz0 : z ≠ 0) (hd : delta ≠ 0) :
    2*z ∈ d ∨ z = delta ∨ 2*(-z) ∈ d ∨ -z = delta := by
  by_cases h₁ : 2*z ∈ d
  · exact Or.inl h₁
  by_cases h₂ : z = delta
  · exact Or.inr (.inl h₂)
  by_cases h₃ : 2*(-z) ∈ d
  · exact Or.inr (.inr (.inl h₃))
  by_cases h₄ : -z = delta
  · exact Or.inr (.inr (.inr h₄))
  exfalso
  have sub : partners z ⊆ 2*sigma :: part s (1-z%2) := by
    intro w hw
    have ha := partners_subset hn h₁ h₂ hw
    have hb := partners_subset hn h₃ h₄
    rw [show partners (-z) = partners z by simp [partners],
        show (-z)%2 = z%2 by omega] at hb
    have hb' := hb hw
    rcases List.mem_cons.mp ha with h|h
    · rcases List.mem_cons.mp hb' with h'|h'
      · omega
      · rcases List.mem_cons.mp h' with h''|h''
        · omega
        · exact h''
    · rcases List.mem_cons.mp h with h'|h'
      · rcases List.mem_cons.mp hb' with h''|h''
        · omega
        · rcases List.mem_cons.mp h'' with h'''|h'''
          · omega
          · exact h'''
      · exact h'
  have h := size (partners_nodup z) sub
  simp only [partners,List.length_map,List.length_range,List.length_cons] at h
  omega

end Queen75.Even
