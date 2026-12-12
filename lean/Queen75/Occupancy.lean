import Queen75.Colours

/-!
The occupancy counts use the coordinates 0 through 74. Thus the
38 even columns in this file correspond to the odd columns of the
centred board. In each axis, a line of a given parity is vacant or
occurs at least once in the corresponding list of queen coordinates.
All the inequalities below hold for any list of queens, with repeats
and even off-board coordinates allowed.
-/
namespace Queen75

def cellGroup (qs : List Cell) (i j : Nat) :=
  qs.filter fun q => (q.1 % 2 == i) && (q.2 % 2 == j)

def vc (qs : List Cell) (i : Nat) :=
  (byParity id (vacant 75 (qs.map Prod.fst)) i).length

def vr (qs : List Cell) (i : Nat) :=
  (byParity id (vacant 75 (qs.map Prod.snd)) i).length

/-- A square has even coordinate sum precisely in the two matching
parity groups. -/
theorem group_lengths (qs : List Cell) :
    (byParity squareSum qs 0).length = (cellGroup qs 0 0).length + (cellGroup qs 1 1).length ∧
    (byParity squareSum qs 1).length = (cellGroup qs 0 1).length + (cellGroup qs 1 0).length := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    have hx : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
    have hy : q.2 % 2 = 0 ∨ q.2 % 2 = 1 := by omega
    have hc : squareSum q % 2 = (q.1 % 2 + q.2 % 2) % 2 := Nat.add_mod _ _ _
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      simp [cellGroup, byParity, List.filter_cons, hc, hx, hy] at ih ⊢ <;> omega

private theorem axis_bound (qs : List Cell) (f : Cell → Nat) (i : Nat) :
    (byParity id (List.range 75) i).length ≤
    (byParity id (vacant 75 (qs.map f)) i).length + (byParity f qs i).length := by
  have nd : (byParity id (List.range 75) i).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have sub : byParity id (List.range 75) i ⊆
      byParity id (vacant 75 (qs.map f)) i ++ (byParity f qs i).map f := by
    intro t ht
    obtain ⟨hr,hi⟩ := List.mem_filter.mp ht
    by_cases occ : t ∈ qs.map f
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp occ
      exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨q,List.mem_filter.mpr ⟨hq, hi⟩,rfl⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr
        ⟨vacant_mem.mpr ⟨List.mem_range.mp hr, occ⟩, hi⟩))
  simpa only [List.length_append, List.length_map] using size_subset nd sub

private theorem col_lengths (qs : List Cell) (i : Nat) :
    (byParity Prod.fst qs i).length =
      (cellGroup qs i 0).length + (cellGroup qs i 1).length := by
  simpa only [byParity, cellGroup, List.filter_filter, Bool.and_comm] using
    (parity_lengths Prod.snd (byParity Prod.fst qs i)).symm

private theorem row_lengths (qs : List Cell) (j : Nat) :
    (byParity Prod.snd qs j).length =
      (cellGroup qs 0 j).length + (cellGroup qs 1 j).length := by
  simpa only [byParity, cellGroup, List.filter_filter] using
    (parity_lengths Prod.fst (byParity Prod.snd qs j)).symm

theorem occupancy_bounds (qs : List Cell) :
    38 ≤ vc qs 0 + (cellGroup qs 0 0).length + (cellGroup qs 0 1).length ∧
    37 ≤ vc qs 1 + (cellGroup qs 1 0).length + (cellGroup qs 1 1).length ∧
    38 ≤ vr qs 0 + (cellGroup qs 0 0).length + (cellGroup qs 1 0).length ∧
    37 ≤ vr qs 1 + (cellGroup qs 0 1).length + (cellGroup qs 1 1).length := by
  have even : (byParity id (List.range 75) 0).length = 38 := by decide
  have odd : (byParity id (List.range 75) 1).length = 37 := by decide
  have x0 := axis_bound qs Prod.fst 0
  have x1 := axis_bound qs Prod.fst 1
  have y0 := axis_bound qs Prod.snd 0
  have y1 := axis_bound qs Prod.snd 1
  rw [even, col_lengths, ← Nat.add_assoc] at x0
  rw [odd, col_lengths, ← Nat.add_assoc] at x1
  rw [even, row_lengths, ← Nat.add_assoc] at y0
  rw [odd, row_lengths, ← Nat.add_assoc] at y1
  exact ⟨x0,x1,y0,y1⟩

/-- Equality in the total column count forces equality on each parity. -/
theorem vc_exact {qs : List Cell} (h : vc qs 0 + vc qs 1 + qs.length = 75) :
    38 = vc qs 0 + (cellGroup qs 0 0).length + (cellGroup qs 0 1).length ∧
    37 = vc qs 1 + (cellGroup qs 1 0).length + (cellGroup qs 1 1).length := by
  obtain ⟨x0,x1,_⟩ := occupancy_bounds qs
  have hp := parity_lengths Prod.fst qs
  rw [col_lengths, col_lengths] at hp
  omega

/-- Equality in the total row count forces equality on each parity. -/
theorem vr_exact {qs : List Cell} (h : vr qs 0 + vr qs 1 + qs.length = 75) :
    38 = vr qs 0 + (cellGroup qs 0 0).length + (cellGroup qs 1 0).length ∧
    37 = vr qs 1 + (cellGroup qs 0 1).length + (cellGroup qs 1 1).length := by
  obtain ⟨_,_,y0,y1⟩ := occupancy_bounds qs
  have hp := parity_lengths Prod.snd qs
  rw [row_lengths, row_lengths] at hp
  omega

private theorem odd_count (qs : List Cell) (f : Cell → Nat) :
    (qs.map fun q => (f q : Int)).sum % 2 = ((byParity f qs 1).length : Int) % 2 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have h : f q % 2 = 0 ∨ f q % 2 = 1 := by omega
    rcases h with h|h <;>
      simp [byParity, List.filter_cons, h] at ih ⊢ <;> omega

/-- Each coordinate sum of a colour has the parity of the number of
queens in its group with that coordinate odd. -/
theorem group_sum_mod (qs : List Cell) :
    ((byParity squareSum qs 0).map fun q => (q.1 : Int)).sum % 2 =
        ((cellGroup qs 1 1).length : Int) % 2 ∧
    ((byParity squareSum qs 0).map fun q => (q.2 : Int)).sum % 2 =
        ((cellGroup qs 1 1).length : Int) % 2 ∧
    ((byParity squareSum qs 1).map fun q => (q.1 : Int)).sum % 2 =
        ((cellGroup qs 1 0).length : Int) % 2 ∧
    ((byParity squareSum qs 1).map fun q => (q.2 : Int)).sum % 2 =
        ((cellGroup qs 0 1).length : Int) % 2 := by
  rw [odd_count _ Prod.fst, odd_count _ Prod.snd, odd_count _ Prod.fst, odd_count _ Prod.snd]
  simp only [byParity, cellGroup, List.filter_filter]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    congr 4 <;> funext q <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, beq_iff_eq, squareSum] <;> omega

end Queen75
