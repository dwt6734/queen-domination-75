import Queen75.LargeSquare
import Queen75.ColourBalance

/-!
# Four simultaneous grids of size nineteen

We keep the original coordinates, so the repeated column is odd
and the repeated row even after choosing an orientation.
-/

namespace Queen75.Eq19

open Spacing Four

structure Board (qs : List Cell) : Prop where
  legal : Legal 75 qs
  dominates : Dominates 75 qs
  length : qs.length = 38
  x : ∀ i, i ≤ 1 → (cols qs i).length = 19
  y : ∀ j, j ≤ 1 → (rows qs j).length = 19
  size : ∀ k, k ≤ 1 → (colour qs k).length = 19
  group : ∀ i j, i ≤ 1 → j ≤ 1 → (cellGroup qs i j).length + j = 10

theorem groups {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38)
    (x₀ : vc qs 0 = 19) (x₁ : vc qs 1 = 19) (y₀ : vr qs 0 = 19) (y₁ : vr qs 1 = 19) :
    (cellGroup qs 0 0).length = 10 ∧ (cellGroup qs 1 1).length = 9 ∧
    ((cellGroup qs 0 1).length = 9 ∧ (cellGroup qs 1 0).length = 10 ∨
     (cellGroup qs 0 1).length = 10 ∧ (cellGroup qs 1 0).length = 9) := by
  obtain ⟨q₀,q₁⟩ := colour_balance ok dom hk
  obtain ⟨a,b,c,d⟩ := occupancy_bounds qs
  obtain ⟨g₀,g₁⟩ := group_lengths qs
  omega

theorem of_oriented {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38)
    (x₀ : vc qs 0 = 19) (x₁ : vc qs 1 = 19) (y₀ : vr qs 0 = 19) (y₁ : vr qs 1 = 19)
    (h : (cellGroup qs 0 1).length = 9) : Board qs := by
  obtain ⟨g₀,g₁,g⟩ := groups ok dom hk x₀ x₁ y₀ y₁
  obtain ⟨q₀,q₁⟩ := colour_balance ok dom hk
  refine ⟨ok,dom,hk,?_,?_,?_,?_⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact x₀
    · exact x₁
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact y₀
    · exact y₁
  · intro k hk
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact q₀
    · exact q₁
  · intro i j hi hj
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> omega

variable {qs : List Cell}

theorem Board.grid (h : Board qs) (i j : Nat) :
    GridCovered (cols qs i) (rows qs j) (colour qs ((i+j)%2)) :=
  subgrid_colour (vacancy_grid h.dominates) i j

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

theorem Board.repeats (h : Board qs) :
    OneRepeat (qs.map Prod.fst) 1 ∧ OneRepeat (qs.map Prod.snd) 0 := by
  have x₀ : vc qs 0 = 19 := h.x 0 (by decide)
  have x₁ : vc qs 1 = 19 := h.x 1 (by decide)
  have y₀ : vr qs 0 = 19 := h.y 0 (by decide)
  have y₁ : vr qs 1 = 19 := h.y 1 (by decide)
  have hx : vc qs 0 + vc qs 1 = (vacant 75 (qs.map Prod.fst)).length := parity_lengths id _
  have hy : vr qs 0 + vr qs 1 = (vacant 75 (qs.map Prod.snd)).length := parity_lengths id _
  have := h.group 0 0 (by decide) (by decide)
  have := h.group 0 1 (by decide) (by decide)
  have := h.group 1 1 (by decide) (by decide)
  constructor
  · apply repeat_parity (i:=0) rfl (by simp [h.length]) _ (by omega)
    · change vc qs 0 + _ + _ = 38
      rw [(axis_groups qs 0).1]
      omega
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact (h.legal.2 p hp).1
  · apply repeat_parity (i:=1) rfl (by simp [h.length]) _ (by omega)
    · change vr qs 1 + _ + _ = 38
      rw [(axis_groups qs 1).2]
      omega
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact (h.legal.2 p hp).2

end Queen75.Eq19
