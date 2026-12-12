import Queen75.Exact

/-!
# Standalone statement

All coordinates are bounded by their types. A placement is an arbitrary
indexed family of squares. The assertion uses ordinary integer differences
and does not refer to a project-specific predicate in its statement.
-/
namespace Queen75

theorem queen_domination_75 (k : Nat) :
    (∃ f : Fin k → Fin 75 × Fin 75, ∀ a b : Fin 75, ∃ i : Fin k,
      (f i).1 = a ∨ (f i).2 = b ∨
      ((f i).1.val - (a.val : Int)).natAbs = ((f i).2.val - (b.val : Int)).natAbs) ↔
      39 ≤ k := by
  have diag (x y : Fin 75) :
      (x.val - (y.val : Int)).natAbs = Standard.absDiff x.val y.val := by
    unfold Standard.absDiff
    omega
  constructor
  · rintro ⟨f,dom⟩
    apply Standard.lower39 f
    rintro ⟨a,b⟩
    obtain ⟨i,h⟩ := dom a b
    rw [diag,diag] at h
    exact ⟨i,h⟩
  · intro bound
    let f : Fin k → Standard.Square := fun i =>
      if h : i.val < 39 then Standard.queens39 ⟨i.val,h⟩ else Standard.queens39 0
    refine ⟨f,?_⟩
    intro a b
    obtain ⟨i,h⟩ := Standard.upper (a,b)
    let j : Fin k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩
    have eq : f j = Standard.queens39 i := by simp [f,j,i.isLt]
    exact ⟨j,by rw [eq,diag,diag]; exact h⟩

end Queen75
