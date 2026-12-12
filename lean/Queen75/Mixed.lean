import Queen75.Even

/-!
Appendix A.2. Coordinates and diagonal labels are as in Even.lean.
The mixed case is reduced to the exception of a single odd column.
-/
namespace Queen75.Even

def Mixed (d s : List Int) (t : Int) : Prop :=
  ∀ x y : Int, -37 ≤ x → x ≤ 37 → -37 ≤ y → y ≤ 37 →
    x%2 = 1 → y%2 = 1 → x = t ∨ x-y ∈ d ∨ x+y ∈ s

def Small (d : List Int) : Prop := ∀ z ∈ d, -72 ≤ z ∧ z ≤ 72

private theorem mixed_swap {d s : List Int} {t : Int} (h : Mixed d s t) :
    Mixed s d t := by
  intro x y hx hX hy hY hxo hyo
  have hh := h x (-y) hx hX (by omega) (by omega) hxo (by omega)
  rw [show x-(-y) = x+y by omega, show x+(-y) = x-y by omega] at hh
  exact hh.imp_right Or.symm

private theorem small_zero {d s : List Int} {t : Int} (hc : Mixed d s t)
    (h : Small s) : 0 ∈ d := by
  have hn : (-74 : Int) ∉ s := by intro h1; have := h (-74) h1; omega
  have hp : (74 : Int) ∉ s := by intro h1; have := h 74 h1; omega
  have h1 : (37 : Int) = t ∨ 0 ∈ d ∨ 74 ∈ s :=
    hc 37 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := hc (-37) (-37) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show (-37 : Int)-(-37) = 0 by decide, show (-37 : Int)+(-37) = -74 by decide] at h2
  by_cases h3 : 0 ∈ d
  · exact h3
  · simp only [h3,hn,hp,or_false] at h1 h2
    omega

def End (k : Nat) (e : Int) : Prop :=
  e = 4*(k:Int)+4 ∨ e = -4*(k:Int)-4

private theorem at_cutoff {d s : List Int} {t : Int} (hc : Mixed d s t)
    {k : Nat} {e : Int} (he : End k e) (hne : e ∉ d) :
    O k ⊆ (2*t-e) :: s := by
  intro z hz
  obtain ⟨i,hi,hz'⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hi
  have hh := hc ((e+z)/2) ((z-e)/2) (by rcases he with h|h <;> omega)
    (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
    (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
    (by rcases he with h|h <;> omega)
  rw [show (e+z)/2-(z-e)/2 = e by rcases he with h|h <;> omega,
      show (e+z)/2+(z-e)/2 = z by rcases he with h|h <;> omega] at hh
  apply List.mem_cons.mpr
  rcases hh with hx|hd|hs
  · left; rcases he with h|h <;> omega
  · contradiction
  · exact Or.inr hs

private theorem first_cutoff {d : List Int} (hd : Small d) (hz : 0 ∈ d) :
    ∃ (k : Nat) (e : Int), k ≤ 18 ∧ E k ⊆ d ∧ End k e ∧ e ∉ d := by
  have aux (n : Nat) (hn : n ≤ 18) :
      (∃ (k : Nat) (e : Int), k ≤ 18 ∧ E k ⊆ d ∧ End k e ∧ e ∉ d) ∨ E n ⊆ d := by
    induction n with
    | zero =>
      right
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hi
      have he : 4*((i:Int)-((0:Nat):Int)) = 0 := by omega
      rw [he]
      exact hz
    | succ n ih =>
      rcases ih (by omega) with h | sub
      · exact Or.inl h
      by_cases hp : 4*(n:Int)+4 ∈ d
      · by_cases hm : -4*(n:Int)-4 ∈ d
        · exact Or.inr (extendE sub hp hm)
        · exact Or.inl ⟨n,_,by omega,sub,Or.inr rfl,hm⟩
      · exact Or.inl ⟨n,_,by omega,sub,Or.inl rfl,hp⟩
  rcases aux 18 (by decide) with h|h
  · exact h
  · refine ⟨18,76,by decide,h,Or.inl rfl,?_⟩
    intro hn
    have := hd _ hn
    omega

private theorem fill {d l : List Int} (hl : l.Nodup) (h : l ⊆ d)
    (he : l.length = d.length) : d.Perm l := by
  obtain ⟨r,hr⟩ := extraction l d hl h
  have h' := hr.length_eq
  rw [List.length_append] at h'
  have h0 : r.length = 0 := by omega
  rw [List.eq_nil_of_length_eq_zero h0, List.append_nil] at hr
  exact hr

private theorem common_block {k : Nat} {d s : List Int} {t e : Int}
    (hc : Mixed d s t) (he : End k e) (hne : e ∉ d) (hks : E k ⊆ s) :
    E k ++ O k ⊆ (2*t-e) :: s := by
  intro x hx
  exact (List.mem_append.mp hx).elim
    (fun h => List.mem_cons_of_mem _ (hks h)) (fun h => at_cutoff hc he hne h)

private theorem flip {k : Nat} {d s : List Int} {t e : Int}
    (hc : Mixed d s t) (he : End k e) (hne : e ∉ d)
    (hks : E k ⊆ s) (hk : k ≤ 18) (hs : s.length = 37) (hsum : s.sum ≠ 0) :
    -e ∈ d := by
  by_cases h : -e ∈ d
  · exact h
  exfalso
  have hf : End k (-e) := by unfold End at *; omega
  have ha := at_cutoff hc he hne
  have hb := at_cutoff hc hf h
  have hsub : E k ++ O k ⊆ s := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hks hz
    · have ha' := List.mem_cons.mp (ha hz)
      have hb' := List.mem_cons.mp (hb hz)
      rcases ha' with hau|has
      · rcases hb' with hbu|hbs
        · rcases he with hu|hu <;> omega
        · exact hbs
      · exact has
  have len : (E k ++ O k).length = s.length := by
    simp only [E,O,List.length_append,List.length_map,List.length_range]
    omega
  exact hsum ((perm_sum (fill (blocks_nodup k k) hsub len)).trans (reference k hk).1)

private theorem shifted_sum {k : Nat} {d s : List Int} {t e f : Int}
    (hc : Mixed d s t) (he : End k e) (hne : e ∉ d) (hf : End k f) (hnf : f ∉ s)
    (hkd : E k ⊆ d) (hks : E k ⊆ s) (hk : k ≤ 18)
    (hd : d.length = 37) (hs : s.length = 37) (hsum : s.sum ≠ 0) :
    (2*t-f) + d.sum = -e := by
  have hm := flip hc he hne hks hk hs hsum
  have len : (E k ++ O k).length = 37 := by
    simp only [E,O,List.length_append,List.length_map,List.length_range]
    omega
  have hsub := common_block (mixed_swap hc) hf hnf hkd
  have hp := (one_extra (blocks_nodup k k) hsub len
    (by simp [hd]) (reference k hk).1).1
  have hmem := hp.subset (List.mem_cons_of_mem _ hm)
  rw [List.mem_cons,List.sum_cons,List.mem_append] at hmem
  rcases hmem with eq|hE|hO
  · exact eq.symm
  · obtain ⟨i,hi,hi'⟩ := List.mem_map.mp hE
    have := List.mem_range.mp hi
    rcases he with h|h <;> omega
  · obtain ⟨i,hi,hi'⟩ := List.mem_map.mp hO
    rcases he with h|h <;> omega

private theorem canonical_hit (k : Nat) (x y : Int) (hx : -37 ≤ x) (hX : x ≤ 37)
    (hy : -37 ≤ y) (hY : y ≤ 37) (h1 : x%2 = 1) (h2 : y%2 = 1)
    (h4 : (x-y)%4 = 0) : x-y ∈ E k ∨ x+y ∈ O k := by
  by_cases h : -4*(k:Int) ≤ x-y ∧ x-y ≤ 4*(k:Int)
  · left
    exact List.mem_map.mpr ⟨((x-y)/4+(k:Int)).toNat,List.mem_range.mpr (by omega),by omega⟩
  · right
    exact List.mem_map.mpr ⟨((x+y+70)/4-(k:Int)).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem mixed_strict {d s : List Int} {t : Int} (hc : Mixed d s t)
    (hd : d.length = 37) (hs : s.length = 37) (hD : Small d) (hS : Small s)
    (ht : t ≠ 0) (hz : d.sum + s.sum = 0) : Strict d s := by
  obtain ⟨k,e,hk,hkd,he,hne⟩ := first_cutoff hD (small_zero hc hS)
  obtain ⟨j,f,hj,hjs,hf,hnf⟩ := first_cutoff hS (small_zero (mixed_swap hc) hD)
  have h₁ : E k ++ O j ⊆ (2*t-f) :: d := by
    intro z h
    exact (List.mem_append.mp h).elim (fun h' => List.mem_cons_of_mem _ (hkd h'))
      (fun h' => at_cutoff (mixed_swap hc) hf hnf h')
  have h₂ : E j ++ O k ⊆ (2*t-e) :: s := by
    intro z h
    exact (List.mem_append.mp h).elim (fun h' => List.mem_cons_of_mem _ (hjs h'))
      (fun h' => at_cutoff hc he hne h')
  have ha := size (blocks_nodup k j) h₁
  have hb := size (blocks_nodup j k) h₂
  simp only [E,O,List.length_append,List.length_map,List.length_range,List.length_cons] at ha hb
  have : j = k := by omega
  subst j
  by_cases hs0 : s.sum = 0
  · have hd0 : d.sum = 0 := by omega
    have len : (E k ++ O k).length = 37 := by
      simp only [E,O,List.length_append,List.length_map,List.length_range]
      omega
    have hpo := (one_extra (blocks_nodup k k) h₁ len
      (by simp [hd]) (reference k hk).1).1
    have hqo := (one_extra (blocks_nodup k k) h₂ len
      (by simp [hs]) (reference k hk).1).1
    rw [List.sum_cons,hd0,Int.add_zero] at hpo
    rw [List.sum_cons,hs0,Int.add_zero] at hqo
    intro x y hx hX hy hY h1 h2
    by_cases h4 : (x-y)%4 = 0
    · rcases canonical_hit k x y hx hX hy hY h1 h2 h4 with hd'|hs'
      · exact Or.inl (hpo.cons_inv.symm.subset (List.mem_append.mpr (.inl hd')))
      · exact Or.inr (hqo.cons_inv.symm.subset (List.mem_append.mpr (.inr hs')))
    · have h5 := canonical_hit k x (-y) hx hX (by omega) (by omega) h1 (by omega) (by omega)
      rw [show x-(-y) = x+y by omega, show x+(-y) = x-y by omega] at h5
      rcases h5 with hs'|hd'
      · exact Or.inr (hqo.cons_inv.symm.subset (List.mem_append.mpr (.inl hs')))
      · exact Or.inl (hpo.cons_inv.symm.subset (List.mem_append.mpr (.inr hd')))
  · have h₃ := shifted_sum hc he hne hf hnf hkd hjs hk hd hs hs0
    have h₄ := shifted_sum (mixed_swap hc) hf hnf he hne hjs hkd hk hs hd (by omega)
    omega

def Core (qs : List Point) : Prop := ∀ p ∈ qs, p.1 % 2 = 0 ∧ p.2 % 2 = 0

/-- Appendix A.2. With a core of 37 even--even queens and the last queen
    on an odd column, if all even lines are occupied, the core diagonals
    cannot cover all odd--odd squares off that column. -/
theorem no_mixed_cover (qs : List Point) (q : Point)
    (hb : InBoard (q :: qs)) (hcore : Core qs) (hlen : qs.length = 37)
    (ht : q.1 % 2 = 1) (hx : axes ⊆ X (q :: qs)) (hy : axes ⊆ Y (q :: qs)) :
    ¬ Mixed (D qs) (S qs) q.1 := by
  intro hc
  have hx' : axes ⊆ X qs := by
    intro z hz
    rcases List.mem_cons.mp (hx hz) with he|h
    · obtain ⟨i,hi,hi'⟩ := List.mem_map.mp hz
      omega
    · exact h
  have hp := fill axes_nodup hx' (by rw [show (X qs).length = 37 by simp [X,hlen]]; decide)
  have hxs := perm_sum hp
  rw [show axes.sum = 0 by decide] at hxs
  have hD : Small (D qs) := by
    intro z hz
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hz
    have h := hb p (List.mem_cons_of_mem _ hp)
    have h' := hcore p hp
    omega
  have hS : Small (S qs) := by
    intro z hz
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hz
    have h := hb p (List.mem_cons_of_mem _ hp)
    have h' := hcore p hp
    omega
  obtain ⟨hd,hs,_⟩ := energy qs
  have strict := mixed_strict hc (by simp [D,hlen]) (by simp [S,hlen]) hD hS (by omega) (by omega)
  apply no_strict_cover (q :: qs) hb (by simp [hlen]) hx hy
  intro x y h1 h2 h3 h4 h5 h6
  rcases strict x y h1 h2 h3 h4 h5 h6 with h|h
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr (List.mem_cons_of_mem _ h)

end Queen75.Even
