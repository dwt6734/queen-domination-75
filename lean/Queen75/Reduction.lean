import Queen75.Frame
import Queen75.Witness

/-! The remaining problem after the upper and lower estimates. -/
namespace Queen75

def IsDominationNumber (n k : Nat) : Prop :=
  HasCover n k ∧ ∀ j, HasCover n j → k ≤ j

theorem extend_one {n k : Nat} (small : k < n) (h : HasCover n k) :
    HasCover n (k+1) := by
  obtain ⟨qs, ⟨unique, onBoard⟩, len, cov⟩ := h
  have size := vacant_size n (qs.map Prod.fst)
  rw [List.length_map, len] at size
  have pos : 0 < (vacant n (qs.map Prod.fst)).length := by omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  obtain ⟨inside, fresh⟩ := vacant_mem.mp hx
  have unused : (x,0) ∉ qs := fun mem => fresh (List.mem_map.mpr ⟨(x,0),mem,rfl⟩)
  refine ⟨(x,0) :: qs, ⟨List.nodup_cons.mpr ⟨unused,unique⟩, ?_⟩, by simp [len], ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | mem
    · exact ⟨inside,by omega⟩
    · exact onBoard q mem
  · intro p hp
    obtain ⟨q,hq,ha⟩ := cov p hp
    exact ⟨q,List.mem_cons_of_mem _ hq,ha⟩

/-- This equivalence explicitly isolates the outstanding exclusion.
It does not assert either side. -/
theorem exact_iff_no38 : IsDominationNumber 75 39 ↔ ¬ HasCover 75 38 := by
  constructor
  · intro h hc
    have := h.2 38 hc
    omega
  · intro h
    refine ⟨upper39, ?_⟩
    intro j hj
    have low := lower37 hj
    by_cases small : j < 39
    · have choices : j = 37 ∨ j = 38 := by omega
      rcases choices with rfl|rfl
      · exact False.elim (h (extend_one (by decide) hj))
      · exact False.elim (h hj)
    · omega
end Queen75
