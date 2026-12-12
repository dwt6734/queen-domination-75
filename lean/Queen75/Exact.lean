import Queen75.Finish
import Queen75.FourthABCComplete
import Queen75.UnequalABCComplete
import Queen75.OddComplete
import Queen75.Standard

/-!
# The domination number of the 75 by 75 queen graph

The proof in this file has no input assumptions. All integer inequalities
used by the three checks in Finish have been established in Lean.
-/
namespace Queen75

/-- No legal set of thirty-eight queens dominates the board. -/
theorem no38 : ¬ HasCover 75 38 :=
  no38_of_checks FourthLP.complete FourthLP.Restricted.complete OddLP.complete

theorem exact39 : IsDominationNumber 75 39 := exact_iff_no38.mpr no38

theorem lower39 {k : Nat} (h : HasCover 75 k) : 39 ≤ k := exact39.2 _ h

/-- The vacancy condition follows from legality and cardinality alone. -/
theorem uncovered {qs : List Cell} (ok : Legal 75 qs) (len : qs.length = 38) :
    ∃ p : Cell, OnBoard 75 p ∧ ∀ q ∈ qs, ¬ Attacks q p := by
  apply Classical.byContradiction
  intro h
  apply no38
  refine ⟨qs,ok,len,?_⟩
  intro p hp
  apply Classical.byContradiction
  intro hn
  exact h ⟨p,hp,fun q hq ht => hn ⟨q,hq,ht⟩⟩

namespace Standard

theorem exact39 : Exact 39 := exact_iff.mpr Queen75.exact39

theorem no38 : ¬ ∃ f : Fin 38 → Square, Dominates f :=
  exact_iff_no38.mp exact39

theorem lower39 {k : Nat} (f : Fin k → Square) (cover : Dominates f) : 39 ≤ k :=
  lower Queen75.exact39 cover


/-- Even a list with repetitions misses some square. -/
theorem uncovered (f : Fin 38 → Square) : ∃ p : Square, ∀ i : Fin 38, ¬ Attacks (f i) p := by
  apply Classical.byContradiction
  intro h
  apply no38
  refine ⟨f,?_⟩
  intro p
  apply Classical.byContradiction
  intro none
  exact h ⟨p,fun i hit => none ⟨i,hit⟩⟩

/-- Public statement with the board bounds and the attack relation expanded. -/
theorem every_38_misses (f : Fin 38 → Fin 75 × Fin 75) :
    ∃ p : Fin 75 × Fin 75, ∀ i : Fin 38,
      (f i).1 ≠ p.1 ∧ (f i).2 ≠ p.2 ∧
      absDiff (f i).1.val p.1.val ≠ absDiff (f i).2.val p.2.val := by
  obtain ⟨p,h⟩ := uncovered f
  exact ⟨p,fun i => ⟨fun e => h i (.inl e),fun e => h i (.inr (.inl e)),
    fun e => h i (.inr (.inr e))⟩⟩

end Standard
end Queen75
