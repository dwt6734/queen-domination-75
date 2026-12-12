import Queen75.FirstReduction

/-!
# Distance from the published two-hole placement

In our zero-based coordinates all but one of the cells in 'near' have
both coordinates odd. A simple intersection bound therefore applies
without assuming that the new queens have distinct rows or columns.
-/
namespace Queen75

def retained (qs : List Cell) := (qs.filter near.contains).length

private theorem overlap_bound (qs : List Cell) (nd : qs.Nodup) :
    retained qs ≤ (cellGroup qs 1 1).length + 1 := by
  have pattern : near.all (fun q => (q == (54,58)) ||
      ((q.1 % 2 == 1) && (q.2 % 2 == 1))) = true := by
    decide +kernel
  have inc : qs.filter near.contains ⊆ (54,58) :: cellGroup qs 1 1 := by
    intro q hq
    obtain ⟨hq,m⟩ := List.mem_filter.mp hq
    have e := List.all_eq_true.mp pattern q (List.contains_iff_mem.mp m)
    simp only [Bool.or_eq_true] at e
    rcases e with h|h
    · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp h))
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hq,h⟩))
  exact size_subset (nd.sublist List.filter_sublist) inc

theorem retained_le_eleven {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) : retained qs ≤ 11 :=
  Nat.le_trans (overlap_bound qs ok.1) (Nat.add_le_add_right (at_most_ten ok dom hk) 1)

theorem new_cells_at_least_27 {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) :
    27 ≤ (qs.filter fun q => !(near.contains q)).length := by
  have le := retained_le_eleven ok dom hk
  unfold retained at le
  have eq := length_partition qs near.contains
  omega

end Queen75
