import Queen75.Problem

/- Re-read the result on the 1-based board, with only addition and
   equality on natural numbers in the statement. No local notation. -/
theorem boardCheck (k : Nat) :
    (∃ x y : Fin k → Nat,
      (∀ i, 1 ≤ x i ∧ x i ≤ 75 ∧ 1 ≤ y i ∧ y i ≤ 75) ∧
      ∀ a b : Nat, 1 ≤ a → a ≤ 75 → 1 ≤ b → b ≤ 75 →
        ∃ i, x i = a ∨ y i = b ∨ x i + b = y i + a ∨ x i + y i = a + b) ↔
    39 ≤ k := by
  rw [← Queen75.queen_domination_75]
  constructor
  · rintro ⟨x, y, h, cover⟩
    let f : Fin k → Fin 75 × Fin 75 := fun i =>
      (⟨x i - 1, by have := h i; omega⟩, ⟨y i - 1, by have := h i; omega⟩)
    refine ⟨f, ?_⟩
    intro a b
    obtain ⟨i, hi⟩ := cover (a.val+1) (b.val+1) (by omega) (by omega) (by omega) (by omega)
    refine ⟨i, ?_⟩
    have := h i
    simp only [f, Fin.ext_iff]
    omega
  · rintro ⟨f, h⟩
    refine ⟨fun i => (f i).1.val+1, fun i => (f i).2.val+1, fun i => ?_, ?_⟩
    · dsimp only; omega
    · intro a b a₁ a₂ b₁ b₂
      obtain ⟨i, hi⟩ := h ⟨a-1, by omega⟩ ⟨b-1, by omega⟩
      refine ⟨i, ?_⟩
      simp only [Fin.ext_iff] at hi
      dsimp only; omega

#check boardCheck
#print axioms boardCheck
