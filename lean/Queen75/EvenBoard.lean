import Queen75.Mixed
import Queen75.Board

/-! From actual domination to the exceptional parity in Appendix A.3.
The reduction to the odd--odd case is independent of the main colour
balance calculation. -/
namespace Queen75.Even

def Full (qs : List Point) : Prop :=
  ∀ x y : Int, -37 ≤ x → x ≤ 37 → -37 ≤ y → y ≤ 37 →
  ∃ p ∈ qs, p.1 = x ∨ p.2 = y ∨ p.1-p.2 = x-y ∨ p.1+p.2 = x+y

private theorem full_transpose {qs : List Point} (hf : Full qs) :
    Full (qs.map Prod.swap) := by
  intro x y hx hX hy hY
  obtain ⟨p,hp,h⟩ := hf y x hy hY hx hX
  refine ⟨p.swap,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  simp only [Prod.fst_swap,Prod.snd_swap]
  omega

private theorem core_transpose {qs : List Point} (hc : Core qs) :
    Core (qs.map Prod.swap) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact (hc r hr).symm

private theorem board_transpose {qs : List Point} (hb : InBoard qs) :
    InBoard (qs.map Prod.swap) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,b,c,d⟩ := hb r hr
  exact ⟨c,d,a,b⟩

private theorem filled_x {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) : axes ⊆ X (q :: qs) := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  by_cases h : x ∈ X (q :: qs)
  · exact h
  exfalso
  have hy (y : Int) (h1 : -37 ≤ y) (h2 : y ≤ 37) (h3 : y%2 = 1) :
      q.2 = y ∨ q.1 - q.2 = x-y ∨ q.1 + q.2 = x+y := by
    obtain ⟨p,hp,hp'⟩ := hf x y (by omega) (by omega) h1 h2
    have hpx : p.1 ≠ x := fun he => h (List.mem_map.mpr ⟨p,hp,he⟩)
    rcases List.mem_cons.mp hp with hq|hl
    · subst p
      exact hp'.resolve_left hpx
    · have := hc p hl
      omega
  have h1 := hy 1 (by decide) (by decide) (by decide)
  have h2 := hy 3 (by decide) (by decide) (by decide)
  have h3 := hy 5 (by decide) (by decide) (by decide)
  have h4 := hy 7 (by decide) (by decide) (by decide)
  omega

theorem filled_axes {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) : axes ⊆ X (q :: qs) ∧ axes ⊆ Y (q :: qs) := by
  refine ⟨filled_x hc hf,?_⟩
  have h := filled_x (q := q.swap) (core_transpose hc) (full_transpose hf)
  simpa [X,Y,List.map_map,Function.comp_def] using h

private theorem last_y_odd {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) (hb : InBoard (q :: qs)) (hlen : qs.length = 37) :
    q.2 % 2 = 1 := by
  obtain ⟨hx,hy⟩ := filled_axes hc hf
  by_cases hey : q.2 % 2 = 1
  · exact hey
  exfalso
  by_cases hex : q.1 % 2 = 1
  · apply no_mixed_cover qs q hb hc hlen hex hx hy
    intro x y h1 h2 h3 h4 h5 h6
    obtain ⟨p,hp,h⟩ := hf x y h1 h2 h3 h4
    rcases List.mem_cons.mp hp with hq|hl
    · subst p
      left
      omega
    · have := hc p hl
      right
      rcases h with h|h|h|h
      · omega
      · omega
      · exact Or.inl (List.mem_map.mpr ⟨p,hl,h⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p,hl,h⟩)
  · apply no_strict_cover (q :: qs) hb (by simp [hlen]) hx hy
    intro x y h1 h2 h3 h4 h5 h6
    obtain ⟨p,hp,h⟩ := hf x y h1 h2 h3 h4
    have hv : p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
      rcases List.mem_cons.mp hp with hq|hl
      · subst p; omega
      · exact hc p hl
    rcases h with h|h|h|h
    · omega
    · omega
    · exact Or.inl (List.mem_map.mpr ⟨p,hp,h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨p,hp,h⟩)

theorem last_odd {qs : List Point} {q : Point} (hc : Core qs)
    (hf : Full (q :: qs)) (hb : InBoard (q :: qs)) (hlen : qs.length = 37) :
    q.1 % 2 = 1 ∧ q.2 % 2 = 1 := by
  exact ⟨last_y_odd (q := q.swap) (core_transpose hc) (full_transpose hf)
    (board_transpose hb) (by simp [hlen]), last_y_odd hc hf hb hlen⟩

def centre (p : Cell) : Point := ((p.1:Int) - 37, (p.2:Int) - 37)

theorem centre_full {qs : List Cell} (hf : Dominates 75 qs) :
    Full (qs.map centre) := by
  intro x y h1 h2 h3 h4
  obtain ⟨p,hp,h⟩ := hf ((x+37).toNat,(y+37).toNat) ⟨by dsimp; omega, by dsimp; omega⟩
  refine ⟨centre p, List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  simp only [Attacks,centre] at h ⊢
  omega

theorem centre_board {qs : List Cell} (hb : Legal 75 qs) :
    InBoard (qs.map centre) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hx,hy⟩ := hb.2 r hr
  simp only [centre]
  omega

/-- For 37 even--even queens and one extra queen on the legal board,
    domination forces the extra queen to be odd--odd in centred coordinates.
    Thus that remaining case is the only one requiring A.3--A.5. -/
theorem exceptional_odd_odd {qs : List Cell} {q : Cell}
    (hb : Legal 75 (q :: qs)) (hf : Dominates 75 (q :: qs))
    (hlen : qs.length = 37) (hc : Core (qs.map centre)) :
    (centre q).1 % 2 = 1 ∧ (centre q).2 % 2 = 1 :=
  last_odd hc (centre_full hf) (centre_board hb) (by simp [hlen])

end Queen75.Even
