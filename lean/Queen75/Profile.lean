import Queen75.Occupancy
import Queen75.EvenBoard
import Queen75.Colours

/-!
From the perimeter bound and two interpolation results to a lower
bound and the profiles of I.5. The hypotheses Cov18 and EvenTight
are kept explicit so the interpolation argument can be checked
independently. As in Occupancy, parity 1 represents the even lines
of the centred board.
-/
namespace Queen75

def Cov18 : Prop :=
  ∀ {xs ys : List Nat} {qs : List Cell}, xs.Nodup → ys.Nodup → GridCovered xs ys qs →
    qs.length = 18 → 2 ≤ xs.length → 2 ≤ ys.length → 37 ≤ xs.length + ys.length →
    ((qs.map fun q => (q.1 : Int)).sum % 2 = 1) →
    ((qs.map fun q => (q.2 : Int)).sum % 2 = 1) → False

def EvenTight : Prop :=
  ∀ {xs ys : List Nat} {qs : List Cell}, xs.Nodup → ys.Nodup → GridCovered xs ys qs →
    1 ≤ xs.length → 1 ≤ ys.length → xs.length + ys.length = 2*qs.length + 2 →
    xs.length%2=0 ∧ ys.length%2=0

private theorem axis_totals (qs : List Cell) :
    vc qs 0 + vc qs 1 = (vacant 75 (qs.map Prod.fst)).length ∧
    vr qs 0 + vr qs 1 = (vacant 75 (qs.map Prod.snd)).length :=
  ⟨parity_lengths id _, parity_lengths id _⟩

private theorem grid_size_at {qs : List Cell} (dom : Dominates 75 qs) (i j : Nat)
    (hx : 0 < vc qs i) (hy : 0 < vr qs j) :
    vc qs i + vr qs j ≤ 2 * (byParity squareSum qs ((i+j)%2)).length + 2 := by
  apply grid_bound_pos _ _ hx hy (subgrid_colour (vacancy_grid dom) i j)
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist

private theorem parity_at_tight (ev : EvenTight) {qs : List Cell}
    (dom : Dominates 75 qs) (i j : Nat) (hx : 0 < vc qs i) (hy : 0 < vr qs j)
    (he : vc qs i + vr qs j = 2 * (byParity squareSum qs ((i+j)%2)).length + 2) :
    vc qs i % 2 = 0 ∧ vr qs j % 2 = 0 := by
  apply ev _ _ (subgrid_colour (vacancy_grid dom) i j) hx hy he
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist

private theorem parity_contra (cov : Cov18) {qs : List Cell}
    (dom : Dominates 75 qs) (i j k : Nat) (hc : (i+j)%2 = k)
    (hk : (byParity squareSum qs k).length = 18)
    (hx : 2 ≤ vc qs i) (hy : 2 ≤ vr qs j) (hg : 37 ≤ vc qs i + vr qs j)
    (sx : ((byParity squareSum qs k).map fun q => (q.1 : Int)).sum % 2 = 1)
    (sy : ((byParity squareSum qs k).map fun q => (q.2 : Int)).sum % 2 = 1) :
    False := by
  have grid := subgrid_colour (vacancy_grid dom) i j
  rw [hc] at grid
  apply cov _ _ grid hk hx hy hg sx sy
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  · exact (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist

/-- If all 37 queens have both coordinates odd, append the centre
in centred coordinates. The list remains a cover, so the appended
point would have both coordinates odd by the exceptional-queen lemma.
That lemma allows a repeated position. -/
private theorem orthodox37 {qs : List Cell} (hb : Legal 75 qs) (hk : qs.length = 37)
    (dom : Dominates 75 qs)
    (hx : (cellGroup qs 0 0).length + (cellGroup qs 0 1).length = 0)
    (hy : (cellGroup qs 0 0).length + (cellGroup qs 1 0).length = 0) :
    False := by
  have empty (i j : Nat) (h : (cellGroup qs i j).length = 0)
      (q : Cell) (hq : q ∈ qs) : q.1%2 ≠ i ∨ q.2%2 ≠ j := by
    by_cases hi : q.1%2 = i
    · refine .inr (fun hj => ?_)
      have hm : q ∈ cellGroup qs i j := List.mem_filter.mpr ⟨hq,by simp [hi,hj]⟩
      rw [List.length_eq_zero_iff.mp h] at hm
      exact List.not_mem_nil hm
    · exact .inl hi
  have core : Even.Core (qs.map Even.centre) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h00 := empty 0 0 (by omega) q hq
    have h01 := empty 0 1 (by omega) q hq
    have h10 := empty 1 0 (by omega) q hq
    simp only [Even.centre]
    omega
  have full : Even.Full ((0,0) :: qs.map Even.centre) := by
    intro x y h1 h2 h3 h4
    obtain ⟨q,hq,h⟩ := Even.centre_full dom x y h1 h2 h3 h4
    exact ⟨q,List.mem_cons_of_mem _ hq,h⟩
  have board : Even.InBoard ((0,0) :: qs.map Even.centre) := by
    intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p
      decide
    · exact Even.centre_board hb p h
  have bad := Even.last_odd core full board (by simpa using hk)
  exact (by decide : (0 : Int) % 2 ≠ 1) bad.1

/-- The frame bound is strict at order 75. The only polynomial
condition invoked here is the parity obstruction for 18 queens. -/
theorem no37_of_cov (cov : Cov18) : ¬ HasCover 75 37 := by
  rintro ⟨qs,hb,hk,dom⟩
  have lx := vacant_size 75 (qs.map Prod.fst)
  have ly := vacant_size 75 (qs.map Prod.snd)
  rw [List.length_map, hk] at lx ly
  have xb : 38 ≤ (vacant 75 (qs.map Prod.fst)).length := by omega
  have yb : 38 ≤ (vacant 75 (qs.map Prod.snd)).length := by omega
  have tot := grid_bound (List.nodup_range.sublist List.filter_sublist)
    (List.nodup_range.sublist List.filter_sublist) (by unfold vacant at xb; omega)
    (by unfold vacant at yb; omega) (vacancy_grid dom)
  change (vacant 75 (qs.map Prod.fst)).length + (vacant 75 (qs.map Prod.snd)).length ≤
    2 * qs.length + 2 at tot
  obtain ⟨tx,ty⟩ := axis_totals qs
  have nx : vc qs 0 + vc qs 1 = 38 := by omega
  have ny : vr qs 0 + vr qs 1 = 38 := by omega
  obtain ⟨xc0,xc1⟩ := vc_exact (qs := qs) (by omega)
  obtain ⟨yr0,yr1⟩ := vr_exact (qs := qs) (by omega)
  obtain ⟨g0,g1⟩ := group_lengths qs
  have gp := parity_lengths squareSum qs
  have x0 : 0 < vc qs 0 := by omega
  have y0 : 0 < vr qs 0 := by omega
  have b00 := grid_size_at dom 0 0 x0 y0
  change vc qs 0 + vr qs 0 ≤ 2 * (byParity squareSum qs 0).length + 2 at b00
  by_cases x1 : 0 < vc qs 1
  · have b10 := grid_size_at dom 1 0 x1 y0
    change vc qs 1 + vr qs 0 ≤ 2 * (byParity squareSum qs 1).length + 2 at b10
    have y1 : 0 < vr qs 1 := by omega
    have b11 := grid_size_at dom 1 1 x1 y1
    have b01 := grid_size_at dom 0 1 x0 y1
    change vc qs 1 + vr qs 1 ≤ 2 * (byParity squareSum qs 0).length + 2 at b11
    change vc qs 0 + vr qs 1 ≤ 2 * (byParity squareSum qs 1).length + 2 at b01
    have g : (byParity squareSum qs 1).length = 18 := by omega
    have n01 : (cellGroup qs 0 1).length = 9 := by omega
    have n10 : (cellGroup qs 1 0).length = 9 := by omega
    obtain ⟨_,_,sx,sy⟩ := group_sum_mod qs
    rw [n10] at sx
    rw [n01] at sy
    exact parity_contra cov dom 0 1 1 rfl g (by omega) (by omega) (by omega) sx sy
  · by_cases y1 : 0 < vr qs 1
    · have b01 := grid_size_at dom 0 1 x0 y1
      change vc qs 0 + vr qs 1 ≤ 2 * (byParity squareSum qs 1).length + 2 at b01
      omega
    · exact orthodox37 hb hk dom (by omega) (by omega)

theorem lower38_of_cov (cov : Cov18) {k : Nat} (h : HasCover 75 k) : 38 ≤ k := by
  have hl := lower37 h
  by_cases hk : k = 37
  · subst k
    exact (no37_of_cov cov h).elim
  · omega

def Balanced19 (qs : List Cell) : Prop :=
  (byParity squareSum qs 0).length = 19 ∧ (byParity squareSum qs 1).length = 19 ∧
  17 ≤ vc qs 0 ∧ vc qs 0 ≤ 20 ∧ 17 ≤ vc qs 1 ∧ vc qs 1 ≤ 20 ∧
  17 ≤ vr qs 0 ∧ vr qs 0 ≤ 20 ∧ 17 ≤ vr qs 1 ∧ vr qs 1 ≤ 20 ∧
  (vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 77 ∨
    (vc qs 0 + vc qs 1 = 40 ∧ vr qs 0 + vr qs 1 = 38) ∨
    (vc qs 0 + vc qs 1 = 38 ∧ vr qs 0 + vr qs 1 = 40))

def Exceptional18 (qs : List Cell) : Prop :=
  (byParity squareSum qs 0).length = 18 ∧ (byParity squareSum qs 1).length = 20 ∧
  (cellGroup qs 1 1).length = 8 ∧ (cellGroup qs 0 0).length = 10 ∧
  ((vc qs 1 = 20 ∧ vr qs 1 = 18 ∧
    (cellGroup qs 1 0).length = 9 ∧ (cellGroup qs 0 1).length = 11 ∧
    17 ≤ vc qs 0 ∧ vc qs 0 ≤ 18 ∧ 19 ≤ vr qs 0 ∧ vr qs 0 ≤ 20) ∨
   (vc qs 1 = 18 ∧ vr qs 1 = 20 ∧
    (cellGroup qs 1 0).length = 11 ∧ (cellGroup qs 0 1).length = 9 ∧
    19 ≤ vc qs 0 ∧ vc qs 0 ≤ 20 ∧ 17 ≤ vr qs 0 ∧ vr qs 0 ≤ 18))


private theorem group_limit (ev : EvenTight) {qs : List Cell} (dom : Dominates 75 qs)
    (i j k : Nat) (hc : (i+j)%2 = k) (hx : 0 < vc qs i) (hy : 0 < vr qs j) :
    vc qs i + vr qs j ≤ 2 * (byParity squareSum qs k).length + 2 ∧
    (vc qs i + vr qs j = 2 * (byParity squareSum qs k).length + 2 →
      vc qs i % 2 = 0 ∧ vr qs j % 2 = 0) := by
  rw [← hc]
  exact ⟨grid_size_at dom i j hx hy, parity_at_tight ev dom i j hx hy⟩

private theorem upper20 (x y z : Nat) (hyz : 37 ≤ y + z)
    (b : x+y ≤ 40) (c : x+z ≤ 40)
    (e : x+y = 40 → x%2 = 0) (f : x+z = 40 → x%2 = 0) :
    x ≤ 20 := by omega

private theorem balanced_profile (ev : EvenTight) {qs : List Cell}
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (x0 : 0 < vc qs 0) (x1 : 0 < vc qs 1)
    (y0 : 0 < vr qs 0) (y1 : 0 < vr qs 1)
    (g0 : (byParity squareSum qs 0).length = 19)
    (g1 : (byParity squareSum qs 1).length = 19) :
    Balanced19 qs := by
  obtain ⟨nx,ny⟩ := axis_totals qs
  obtain ⟨a,b,h⟩ := vacancies_38 dom hk
  rw [← nx] at a
  rw [← ny] at b
  rw [← nx, ← ny] at h
  obtain ⟨b00,e00⟩ := group_limit ev dom 0 0 0 rfl x0 y0
  obtain ⟨b01,e01⟩ := group_limit ev dom 0 1 1 rfl x0 y1
  obtain ⟨b10,e10⟩ := group_limit ev dom 1 0 1 rfl x1 y0
  obtain ⟨b11,e11⟩ := group_limit ev dom 1 1 0 rfl x1 y1
  rw [g0] at b00 b11 e00 e11
  rw [g1] at b01 b10 e01 e10
  have ax0 := upper20 _ _ _ b b00 b01 (fun w => (e00 w).1) (fun w => (e01 w).1)
  have ax1 := upper20 _ _ _ b b10 b11 (fun w => (e10 w).1) (fun w => (e11 w).1)
  have ay0 := upper20 (vr qs 0) _ _ a
    (Nat.add_comm _ _ ▸ b00) (Nat.add_comm _ _ ▸ b10)
    (fun w => (e00 (Nat.add_comm _ _ ▸ w)).2) (fun w => (e10 (Nat.add_comm _ _ ▸ w)).2)
  have ay1 := upper20 (vr qs 1) _ _ a
    (Nat.add_comm _ _ ▸ b01) (Nat.add_comm _ _ ▸ b11)
    (fun w => (e01 (Nat.add_comm _ _ ▸ w)).2) (fun w => (e11 (Nat.add_comm _ _ ▸ w)).2)
  refine ⟨g0, g1, ?_, ax0, ?_, ax1, ?_, ay0, ?_, ay1, ?_⟩
  · omega
  · omega
  · omega
  · omega
  by_cases tight : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 = 78
  · have p := ev (xs := vacant 75 (qs.map Prod.fst)) (ys := vacant 75 (qs.map Prod.snd))
      (List.nodup_range.sublist List.filter_sublist)
      (List.nodup_range.sublist List.filter_sublist) (vacancy_grid dom)
      (by rw [← nx]; omega) (by rw [← ny]; omega) (by rw [← nx, ← ny]; omega)
    rw [← nx, ← ny] at p
    right
    omega
  · exact .inl (by omega)

/-- The two grids of a colour with 18 queens cannot have parity-group
counts 9 and 9. The other coordinates do not enter this test. -/
private theorem no_nines (cov : Cov18) {qs : List Cell} (dom : Dominates 75 qs)
    (i j k l m : Nat) (hij : (i+j)%2 = m) (hkl : (k+l)%2 = m)
    (hi : 2 ≤ vc qs i) (hj : 2 ≤ vr qs j)
    (hk : 2 ≤ vc qs k) (hl : 2 ≤ vr qs l)
    (h : 74 ≤ vc qs i + vc qs k + vr qs j + vr qs l)
    (g : (byParity squareSum qs m).length = 18)
    (sx : ((byParity squareSum qs m).map fun q => (q.1 : Int)).sum % 2 = 1)
    (sy : ((byParity squareSum qs m).map fun q => (q.2 : Int)).sum % 2 = 1) :
    False := by
  by_cases big : 37 ≤ vc qs i + vr qs j
  · exact parity_contra cov dom i j m hij g hi hj big sx sy
  · exact parity_contra cov dom k l m hkl g hk hl (by omega) sx sy

/-- When the colour of the mixed-parity squares has size 18, the
occupancy inequalities force nine queens in each orientation. -/
private theorem mixed_eighteen (cov : Cov18) {qs : List Cell} (dom : Dominates 75 qs)
    (hk : qs.length = 38) (x0 : 16 ≤ vc qs 0) (x1 : 16 ≤ vc qs 1)
    (y0 : 16 ≤ vr qs 0) (y1 : 16 ≤ vr qs 1)
    (g : (byParity squareSum qs 1).length = 18) : False := by
  obtain ⟨nx,ny⟩ := axis_totals qs
  obtain ⟨a,b,_⟩ := vacancies_38 dom hk
  rw [← nx] at a
  rw [← ny] at b
  have p := parity_lengths squareSum qs
  obtain ⟨r,s⟩ := group_lengths qs
  obtain ⟨c0,c1,d0,d1⟩ := occupancy_bounds qs
  have b01 := grid_size_at dom 0 1 (by omega) (by omega)
  have b10 := grid_size_at dom 1 0 (by omega) (by omega)
  change vc qs 0 + vr qs 1 ≤ 2 * (byParity squareSum qs 1).length + 2 at b01
  change vc qs 1 + vr qs 0 ≤ 2 * (byParity squareSum qs 1).length + 2 at b10
  have m01 : (cellGroup qs 0 1).length = 9 := by omega
  have m10 : (cellGroup qs 1 0).length = 9 := by omega
  obtain ⟨_,_,sx,sy⟩ := group_sum_mod qs
  rw [m10] at sx
  rw [m01] at sy
  exact no_nines cov dom 0 1 1 0 1 rfl rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) g sx sy

private theorem same_eighteen (cov : Cov18) (ev : EvenTight) {qs : List Cell}
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (x0 : 16 ≤ vc qs 0) (x1 : 16 ≤ vc qs 1) (x1' : vc qs 1 ≤ 21)
    (y0 : 16 ≤ vr qs 0) (y1 : 16 ≤ vr qs 1) (y1' : vr qs 1 ≤ 21)
    (g : (byParity squareSum qs 0).length = 18) : Exceptional18 qs := by
  obtain ⟨nx,ny⟩ := axis_totals qs
  obtain ⟨a,b,_⟩ := vacancies_38 dom hk
  rw [← nx] at a
  rw [← ny] at b
  have p := parity_lengths squareSum qs
  have g1 : (byParity squareSum qs 1).length = 20 := by omega
  obtain ⟨r,s⟩ := group_lengths qs
  obtain ⟨c0,c1,d0,d1⟩ := occupancy_bounds qs
  obtain ⟨b00,e00⟩ := group_limit ev dom 0 0 0 rfl (by omega) (by omega)
  obtain ⟨b11,e11⟩ := group_limit ev dom 1 1 0 rfl (by omega) (by omega)
  rw [g] at b00 e00 b11 e11
  have ne9 : (cellGroup qs 1 1).length ≠ 9 := by
    intro h9
    obtain ⟨sx,sy,_⟩ := group_sum_mod qs
    rw [h9] at sx sy
    exact no_nines cov dom 0 0 1 1 0 rfl rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) g sx sy
  have m11 : (cellGroup qs 1 1).length = 8 := by omega
  have m00 : (cellGroup qs 0 0).length = 10 := by omega
  have tight : vc qs 1 + vr qs 1 = 38 := by omega
  obtain ⟨evenx,eveny⟩ := e11 tight
  refine ⟨g,g1,m11,m00,?_⟩
  have orient : vc qs 1 = 20 ∨ vc qs 1 = 18 := by omega
  rcases orient with h|h
  · left
    omega
  · right
    omega

/-- The two alternatives of I.5 with the extra four-repetition profile
still allowed. No bound from I.6--I.10 is assumed. -/
theorem profile_of_mixed (cov : Cov18) (ev : EvenTight) {qs : List Cell}
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (x0 : 0 < vc qs 0) (x1 : 0 < vc qs 1)
    (y0 : 0 < vr qs 0) (y1 : 0 < vr qs 1) :
    Balanced19 qs ∨ Exceptional18 qs := by
  have alt := colour_alternatives dom hk
  change ((vc qs 0 = 0 ∨ vc qs 1 = 0) ∧ (vr qs 0 = 0 ∨ vr qs 1 = 0)) ∨
    (18 ≤ (byParity squareSum qs 0).length ∧ 18 ≤ (byParity squareSum qs 1).length ∧
     (byParity squareSum qs 0).length ≤ 20 ∧ (byParity squareSum qs 1).length ≤ 20 ∧
     16 ≤ vc qs 0 ∧ vc qs 0 ≤ 21 ∧ 16 ≤ vc qs 1 ∧ vc qs 1 ≤ 21 ∧
     16 ≤ vr qs 0 ∧ vr qs 0 ≤ 21 ∧ 16 ≤ vr qs 1 ∧ vr qs 1 ≤ 21) at alt
  rcases alt with h|⟨a,b,_,_,c0,_,c1,c1',d0,_,d1,d1'⟩
  · omega
  have p := parity_lengths squareSum qs
  by_cases same : (byParity squareSum qs 0).length = 18
  · exact .inr (same_eighteen cov ev dom hk c0 c1 c1' d0 d1 d1' same)
  have mix : (byParity squareSum qs 1).length ≠ 18 := mixed_eighteen cov dom hk c0 c1 d0 d1
  exact .inl (balanced_profile ev dom hk x0 x1 y0 y1 (by omega) (by omega))

end Queen75
