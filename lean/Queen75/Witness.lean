import Queen75.Board

namespace Queen75

/-- Östergård and Weakley (2001), R29, page 12, shifted by (37,37). -/
def near : List Cell :=
  [(1, 23), (3, 45), (5, 59), (7, 37), (9, 17), (11, 57), (13, 7), (15, 25), (17, 15), (19, 69), (21, 55), (23, 5), (25, 49), (27, 43), (29, 67), (31, 21), (33, 3), (35, 31), (37, 63), (39, 51), (41, 41), (43, 61), (45, 33), (47, 39), (49, 13), (51, 9), (53, 27), (54, 58), (55, 1), (57, 71), (59, 65), (61, 11), (63, 29), (65, 19), (67, 53), (69, 47), (71, 73), (73, 35)]

def witness := (37,0) :: near

theorem legal_witness : Legal 75 witness := by
  unfold Legal OnBoard
  decide +kernel

theorem size_witness : witness.length = 39 := by rfl

def holes (x y : Nat) : Bool := (x == 16 || x == 58) && y == 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem row_test : (List.range 75).all (fun x =>
    (List.range 75).all fun y => hits near x y == !holes x y) = true := by
  decide +kernel

theorem two_missed (x y : Nat) (hx : x < 75) (hy : y < 75) :
    ¬ Covers near (x,y) ↔ (x = 16 ∨ x = 58) ∧ y = 0 := by
  have eq := List.all_eq_true.mp (List.all_eq_true.mp row_test x
      (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
  simp only [beq_iff_eq] at eq
  rw [← hits_iff, eq]
  simp [holes] <;> omega

theorem covers_witness : Dominates 75 witness := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_cases h : Covers near (x,y)
  · obtain ⟨q,hq,ha⟩ := h
    exact ⟨q,List.mem_cons_of_mem _ hq,ha⟩
  · obtain ⟨_,hy0⟩ := (two_missed x y hx hy).mp h
    exact ⟨(37,0),List.mem_cons_self,Or.inr (Or.inl hy0.symm)⟩

theorem upper39 : HasCover 75 39 :=
  ⟨witness, legal_witness, size_witness, covers_witness⟩
end Queen75
