import Queen75.Orthodox
import Queen75.BoardResidues

/-!
Part IV.1, selection of the mixed-parity grid, and IV.8, the translated
modulo-three restriction. The board uses coordinates 0 through 74.
Translating to centred coordinates interchanges the names of the two
parities on both axes. The two colours keep their names.
-/

namespace Queen75

open Spacing

private theorem balanced_length {qs : List Cell} (h : Balanced19 qs) :
    qs.length = 38 := by
  rw [← parity_lengths squareSum qs,h.1,h.2.1]

private theorem axis_bounds {qs : List Cell} (h : Balanced19 qs) :
    (∀ i, i ≤ 1 → 17 ≤ (linesOf (qs.map Prod.fst) i).length) ∧
    (∀ i, i ≤ 1 → 17 ≤ (linesOf (qs.map Prod.snd) i).length) := by
  obtain ⟨_,_,a,_,b,_,c,_,d,_⟩ := h
  constructor
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact a
    · exact b
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact c
    · exact d

private theorem swap_board {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs) :
    Legal 75 (qs.map Prod.swap) ∧ Dominates 75 (qs.map Prod.swap) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun {_ _} h e => h (Prod.swap_inj.mp e)) ok.1)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (ok.2 q hq).symm
  · intro p hp
    obtain ⟨q,hq,h⟩ := dom p.swap hp.symm
    refine ⟨q.swap,List.mem_map_of_mem hq,?_⟩
    simp only [Attacks,Prod.fst_swap,Prod.snd_swap] at h ⊢
    omega

private theorem swap_colour (qs : List Cell) (k : Nat) :
    colour (qs.map Prod.swap) k = (colour qs k).map Prod.swap := by
  simp only [colour,byParity,List.filter_map,Function.comp_def,squareSum,
    Prod.fst_swap,Prod.snd_swap,Nat.add_comm]

/-- Transposition negates the translated differences and preserves the
sums, hence preserves the number of labels divisible by three. -/
theorem score_swap (qs : List Cell) (k : Nat) (a b : Int) :
    score (qs.map Prod.swap) k b a = score qs k a b := by
  simp only [score,swap_colour,nr,res,D,S,List.map_map,List.filter_map,
    List.length_map,Function.comp_def,move,shift,Prod.snd_swap,Prod.fst_swap]
  congr 4 <;> funext p <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq] <;> omega

/-- IV.8 on an actual board with distinct rows or distinct columns.
The translation can be chosen independently on each axis. -/
theorem balanced_mod_three {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (h : Balanced19 qs)
    (dist : (qs.map Prod.fst).Nodup ∨ (qs.map Prod.snd).Nodup) (a b : Int) :
    score qs 0 a b ≤ 33 ∧ score qs 1 a b ≤ 33 := by
  obtain ⟨cx,cy⟩ := axis_bounds h
  rcases dist with hx|hy
  · obtain ⟨ok',dom'⟩ := swap_board ok dom
    have h0 : (colour qs 0).length = 19 := h.1
    have h1 : (colour qs 1).length = 19 := h.2.1
    rw [← score_swap qs 0,← score_swap qs 1]
    refine board_mod_three ok' dom' ?_ ?_ ?_ ?_ ?_ b a
    · simpa [List.map_map,Function.comp_def] using hx
    · simp [swap_colour,h0]
    · simp [swap_colour,h1]
    · simpa [List.map_map,Function.comp_def] using cy
    · simpa [List.map_map,Function.comp_def] using cx
  · exact board_mod_three ok dom hy h.1 h.2.1 cx cy a b

private def occupied (ts : List Nat) := (List.range 75).filter ts.contains

private theorem occupied_partition (ts : List Nat) :
    (occupied ts ++ vacant 75 ts).Perm (List.range 75) :=
  List.filter_append_perm ts.contains (List.range 75)

private theorem occupied_length (ts : List Nat) :
    (occupied ts).length + (vacant 75 ts).length = 75 := by
  simpa only [List.length_append,List.length_range] using
    (occupied_partition ts).length_eq

private theorem ordered_subset {l : List Nat} (hd : l.Nodup) {t : List Nat} (hs : l ⊆ t) :
    ∃ r, t.Perm (l ++ r) := by
  induction l generalizing t with
  | nil => exact ⟨t,.refl _⟩
  | cons x xs ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp hd
    have hx : x ∈ t := hs List.mem_cons_self
    have sub : xs ⊆ t.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact hn hy
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hy))
    obtain ⟨r,hr⟩ := ih hh sub
    exact ⟨r,(List.perm_cons_erase hx).trans (.cons x hr)⟩

private theorem extra_lines (ts : List Nat) : ∃ r, ts.Perm (occupied ts ++ r) :=
  ordered_subset (List.nodup_range.sublist List.filter_sublist)
    (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)

/-- Equality in the vacancy bound forces all coordinates to be distinct. -/
theorem distinct_of_vacancies {ts : List Nat} (ht : ts.length = 38)
    (hv : (vacant 75 ts).length = 37) : ts.Nodup := by
  obtain ⟨r,hr⟩ := extra_lines ts
  have hl := hr.length_eq
  rw [List.length_append] at hl
  have := occupied_length ts
  rw [List.eq_nil_of_length_eq_zero (show r.length = 0 by omega),List.append_nil] at hr
  exact hr.symm.nodup (List.nodup_range.sublist List.filter_sublist)

private theorem vacancy_totals (qs : List Cell) :
    vc qs 0 + vc qs 1 = (vacant 75 (qs.map Prod.fst)).length ∧
    vr qs 0 + vr qs 1 = (vacant 75 (qs.map Prod.snd)).length :=
  ⟨parity_lengths id _,parity_lengths id _⟩

theorem distinct_axis {qs : List Cell} (hk : qs.length = 38)
    (hv : vc qs 0 + vc qs 1 = 37 ∨ vr qs 0 + vr qs 1 = 37) :
    (qs.map Prod.fst).Nodup ∨ (qs.map Prod.snd).Nodup := by
  obtain ⟨hx,hy⟩ := vacancy_totals qs
  rw [hx,hy] at hv
  exact hv.imp (distinct_of_vacancies (by simp [hk])) (distinct_of_vacancies (by simp [hk]))

/-- A total of at most 75 vacancies across the two axes means at most
one repetition. This already suffices for the modulo-three bound, with
no restriction on whether a parity class has size 20. -/
theorem mod_three_one_repeat {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (h : Balanced19 qs)
    (ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75) (a b : Int) :
    score qs 0 a b ≤ 33 ∧ score qs 1 a b ≤ 33 := by
  have hk := balanced_length h
  obtain ⟨x,y,_⟩ := vacancies_38 dom hk
  obtain ⟨hx,hy⟩ := vacancy_totals qs
  exact balanced_mod_three ok dom h (distinct_axis hk (by omega)) a b

/-- Removing one occurrence of a coordinate of parity i leaves a list
without repetitions, which still contains that coordinate. -/
def OneRepeat (ts : List Nat) (i : Nat) : Prop :=
  ∃ r xs, r%2 = i ∧ r ∈ xs ∧ xs.Nodup ∧ ts.Perm (r :: xs)

private theorem repeat_parity {ts : List Nat} {i j : Nat} (hij : i+j = 1)
    (ht : ts.length = 38) (ok : ∀ t ∈ ts, t < 75) (hv : (vacant 75 ts).length = 38)
    (hi : (linesOf ts i).length + (byParity id ts i).length + i = 38) :
    OneRepeat ts j := by
  have full : (byParity id (List.range 75) i).length + i = 38 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> decide
  have hp := ((occupied_partition ts).filter (fun t => t%2 == i)).length_eq
  rw [List.filter_append,List.length_append] at hp
  change (byParity id (occupied ts) i).length + (linesOf ts i).length =
    (byParity id (List.range 75) i).length at hp
  obtain ⟨r,hr⟩ := extra_lines ts
  have hl := hr.length_eq
  rw [List.length_append] at hl
  have := occupied_length ts
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  have perm : ts.Perm (u :: occupied ts) := hr.trans List.perm_append_comm
  have hu : u ∈ ts := perm.symm.subset List.mem_cons_self
  refine ⟨u,occupied ts,?_,List.mem_filter.mpr
    ⟨List.mem_range.mpr (ok _ hu),List.contains_iff_mem.mpr hu⟩,
    List.nodup_range.sublist List.filter_sublist,perm⟩
  by_cases he : u%2 = i
  · have hpar := (perm.filter (fun t => t%2 == i)).length_eq
    rw [List.filter_cons,if_pos (beq_iff_eq.mpr he),List.length_cons] at hpar
    change (byParity id ts i).length = (byParity id (occupied ts) i).length + 1 at hpar
    omega
  · omega

private theorem axis_groups (qs : List Cell) (i : Nat) :
    (byParity id (qs.map Prod.fst) i).length =
      (cellGroup qs i 0).length + (cellGroup qs i 1).length ∧
    (byParity id (qs.map Prod.snd) i).length =
      (cellGroup qs 0 i).length + (cellGroup qs 1 i).length := by
  constructor
  · simpa only [byParity,cellGroup,List.filter_map,List.length_map,Function.comp_def,
      id_eq,List.filter_filter,Bool.and_comm] using
      (parity_lengths Prod.snd (byParity Prod.fst qs i)).symm
  · simpa only [byParity,cellGroup,List.filter_map,List.length_map,Function.comp_def,
      id_eq,List.filter_filter] using
      (parity_lengths Prod.fst (byParity Prod.snd qs i)).symm

/-- The selected product is 19 by 19. At equality on both axes the
complementary product is 18 by 18. Otherwise exactly one of its axes
has size 19, and the repeated line belongs to that parity class. -/
def ComplementProfile (qs : List Cell) (i j : Nat) : Prop :=
  (vc qs j = 18 ∧ vr qs i = 18 ∧
    (qs.map Prod.fst).Nodup ∧ (qs.map Prod.snd).Nodup) ∨
  (vc qs j = 19 ∧ vr qs i = 18 ∧
    OneRepeat (qs.map Prod.fst) j ∧ (qs.map Prod.snd).Nodup) ∨
  (vc qs j = 18 ∧ vr qs i = 19 ∧
    (qs.map Prod.fst).Nodup ∧ OneRepeat (qs.map Prod.snd) i)

structure SelectedGrid (qs : List Cell) (i j : Nat) : Prop where
  opposite : i+j = 1
  columns : vc qs i = 19
  rows : vr qs j = 19
  matching : (cellGroup qs i j).length = 9
  complementary : (cellGroup qs j i).length = 10
  equalEven : (cellGroup qs 0 0).length = 10
  equalOdd : (cellGroup qs 1 1).length = 9
  profile : ComplementProfile qs i j
  covered : GridCovered (linesOf (qs.map Prod.fst) i) (linesOf (qs.map Prod.snd) j)
    (colour qs 1)
  otherCovered : GridCovered (linesOf (qs.map Prod.fst) j) (linesOf (qs.map Prod.snd) i)
    (colour qs 1)
  sameColumns : GridCovered (linesOf (qs.map Prod.fst) i) (linesOf (qs.map Prod.snd) i)
    (colour qs 0)
  sameRows : GridCovered (linesOf (qs.map Prod.fst) j) (linesOf (qs.map Prod.snd) j)
    (colour qs 0)

private theorem selection {qs : List Cell} (h : Balanced19 qs)
    (small : vc qs 0 ≠ 20 ∧ vc qs 1 ≠ 20 ∧ vr qs 0 ≠ 20 ∧ vr qs 1 ≠ 20)
    (ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75)
    (hx : 37 ≤ vc qs 0 + vc qs 1) (hy : 37 ≤ vr qs 0 + vr qs 1) :
    (cellGroup qs 0 0).length = 10 ∧ (cellGroup qs 1 1).length = 9 ∧
    ((vc qs 0 = 19 ∧ vr qs 1 = 19 ∧ (cellGroup qs 0 1).length = 9 ∧
       (cellGroup qs 1 0).length = 10) ∨
     (vc qs 1 = 19 ∧ vr qs 0 = 19 ∧ (cellGroup qs 1 0).length = 9 ∧
       (cellGroup qs 0 1).length = 10)) := by
  obtain ⟨a,b,c,d⟩ := occupancy_bounds qs
  obtain ⟨g₀,g₁⟩ := group_lengths qs
  obtain ⟨p,q,_,x,_,y,_,z,_,w,_⟩ := h
  have x0 : vc qs 0 ≤ 19 := by omega
  have x1 : vc qs 1 ≤ 19 := by omega
  have y0 : vr qs 0 ≤ 19 := by omega
  have y1 : vr qs 1 ≤ 19 := by omega
  clear small
  have h00 : (cellGroup qs 0 0).length = 10 := by omega
  refine ⟨h00,by omega,?_⟩
  by_cases h01 : (cellGroup qs 0 1).length = 9
  · exact .inl ⟨by omega,by omega,h01,by omega⟩
  · exact .inr ⟨by omega,by omega,by omega,by omega⟩

private theorem complement {qs : List Cell} {i j : Nat} (ok : Legal 75 qs)
    (hk : qs.length = 38) (ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75)
    (hij : i+j = 1) (hx : vc qs i = 19) (hy : vr qs j = 19)
    (g : (cellGroup qs i j).length = 9)
    (g0 : (cellGroup qs 0 0).length = 10) (g1 : (cellGroup qs 1 1).length = 9) :
    ComplementProfile qs i j := by
  have vx : 37 ≤ (vacant 75 (qs.map Prod.fst)).length := by
    have := vacant_size 75 (qs.map Prod.fst)
    rw [List.length_map,hk] at this
    omega
  have vy : 37 ≤ (vacant 75 (qs.map Prod.snd)).length := by
    have := vacant_size 75 (qs.map Prod.snd)
    rw [List.length_map,hk] at this
    omega
  obtain ⟨x,y⟩ := vacancy_totals qs
  have hxy : vc qs i + vc qs j = (vacant 75 (qs.map Prod.fst)).length ∧
      vr qs i + vr qs j = (vacant 75 (qs.map Prod.snd)).length ∧
      (linesOf (qs.map Prod.fst) i).length + (byParity id (qs.map Prod.fst) i).length + i = 38 ∧
      (linesOf (qs.map Prod.snd) j).length + (byParity id (qs.map Prod.snd) j).length + j = 38 := by
    change _ ∧ _ ∧ vc qs i + _ + _ = 38 ∧ vr qs j + _ + _ = 38
    rw [(axis_groups qs i).1,(axis_groups qs j).2]
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  obtain ⟨xx,yy,dx,dy⟩ := hxy
  have kx : (qs.map Prod.fst).length = 38 := by simp [hk]
  have ky : (qs.map Prod.snd).length = 38 := by simp [hk]
  by_cases rx : vc qs j = 19
  · refine .inr (.inl ⟨rx,by omega,repeat_parity hij kx ?_ (by omega) dx,
      distinct_of_vacancies ky (by omega)⟩)
    intro t hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact (ok.2 p hp).1
  have xd := distinct_of_vacancies kx (by omega)
  by_cases ry : vr qs i = 19
  · refine .inr (.inr ⟨by omega,ry,xd,
      repeat_parity (show j+i = 1 by omega) ky ?_ (by omega) dy⟩)
    intro t hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact (ok.2 p hp).2
  exact .inl ⟨by omega,by omega,xd,distinct_of_vacancies ky (by omega)⟩

/-- Conditional entry to IV.1. Only the two numerical restrictions
drawn from earlier parts are used beyond the balanced profile.
In the repeated-column case the alternative same-parity 19 by 19
product in IV.1.2 is the product with both parities j. -/
theorem select_final_grid {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (h : Balanced19 qs)
    (small : vc qs 0 ≠ 20 ∧ vc qs 1 ≠ 20 ∧ vr qs 0 ≠ 20 ∧ vr qs 1 ≠ 20)
    (ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75) :
    ∃ i j, SelectedGrid qs i j := by
  have hk := balanced_length h
  obtain ⟨x,y,_⟩ := vacancies_38 dom hk
  obtain ⟨hx,hy⟩ := vacancy_totals qs
  obtain ⟨g0,g1,choice⟩ := selection h small ht (by omega) (by omega)
  have build (i j : Nat) (ij : i+j = 1) (xi : vc qs i = 19) (yj : vr qs j = 19)
      (gij : (cellGroup qs i j).length = 9) (gji : (cellGroup qs j i).length = 10) :
      SelectedGrid qs i j := by
    refine ⟨ij,xi,yj,gij,gji,g0,g1,complement ok hk ht ij xi yj gij g0 g1,?_,?_,?_,?_⟩
    · have t := subgrid_colour (vacancy_grid dom) i j
      rw [ij] at t
      exact t
    · have t := subgrid_colour (vacancy_grid dom) j i
      rw [Nat.add_comm j i,ij] at t
      exact t
    · have t := subgrid_colour (vacancy_grid dom) i i
      rw [show (i+i)%2=0 by omega] at t
      exact t
    · have t := subgrid_colour (vacancy_grid dom) j j
      rw [show (j+j)%2=0 by omega] at t
      exact t
  rcases choice with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact ⟨0,1,build 0 1 rfl a b c d⟩
  · exact ⟨1,0,build 1 0 rfl a b c d⟩

end Queen75
