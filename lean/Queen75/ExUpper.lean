import Queen75.ExWeight

/-!
# Summing the pointwise estimate

In either diagonal direction, count each label just once. Reading the
list from the end, a label contributes zero if it already occurs, and
otherwise contributes its full weighted value minus its credit.
-/
namespace Queen75.Imbalance
open Queen75.Spacing

private theorem label_step (A F l : Int) (ls : List Int) :
    ∃ c : Int, (c = 0 ∨ c = earned A F l) ∧
      800*cap A F (l::ls) - allowance A F (l::ls) =
        800*cap A F ls - allowance A F ls + c := by
  by_cases h : l ∈ ls
  · exact ⟨0,.inl rfl,by simp only [cap, allowance, distinct, if_pos h, Int.add_zero]⟩
  · refine ⟨earned A F l,.inr rfl,?_⟩
    simp only [cap, allowance, distinct, if_neg h, tot, List.map_cons, List.sum_cons, earned]
    omega

private theorem charge_step (A F : Int) (p : Pt) (ps : List Pt) :
    charge A F (p::ps) = charge A F ps + pay A F p.1 + pay F A p.2 := by
  simp only [charge, tot, List.map_cons, List.sum_cons]
  omega

/-- The total estimate remains valid when a queen adds a new label in
only one direction or in neither direction. -/
theorem Pointwise.upper {A F : Int} (w : Pointwise A F) {ps : List Pt}
    (ev : ∀ p ∈ ps, p.1%2 = p.2%2) :
    2*charge A F ps + 800*(cap A F (D ps)+cap A F (S ps)) ≤
      3200*(ps.length:Int) + allowance A F (D ps)+allowance A F (S ps) := by
  induction ps with
  | nil => simp [charge, tot, cap, allowance, D, S, distinct]
  | cons p ps ih =>
    have prev := ih (fun q hq => ev _ (List.mem_cons_of_mem _ hq))
    obtain ⟨d,hd,ed⟩ := label_step A F (p.2-p.1) (D ps)
    obtain ⟨r,hr,er⟩ := label_step A F (p.2+p.1) (S ps)
    have := w _ _ (ev p List.mem_cons_self) _ _ hd hr
    rw [charge_step,List.length_cons]
    change 2*(charge A F ps + pay A F p.1 + pay F A p.2) +
        800*(cap A F ((p.2-p.1)::D ps)+cap A F ((p.2+p.1)::S ps)) ≤
      3200*((ps.length+1:Nat):Int) +
        allowance A F ((p.2-p.1)::D ps)+allowance A F ((p.2+p.1)::S ps)
    omega

end Queen75.Imbalance
