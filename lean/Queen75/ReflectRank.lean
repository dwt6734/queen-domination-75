import Queen75.Unpaired

/-!
# Two coefficient rows for reflection

Write Pᵢ and Qᵢ for the coefficients of the two unknowns at index i.
The first and third rows suffice at all the widths below. Only the
binomial coefficients of the covering product enter the certificates.
-/
namespace Queen75.ZI
open Queen75.Unpaired

def Width (n a b : Nat) : Prop :=
  ((n=18 ∨ n=38) ∧ a=n+2 ∧ (b=n ∨ (n=38 ∧ b=37))) ∨
  ((n=9 ∨ n=19) ∧ a=n+1 ∧ (b=n ∨ b=n+1))

private def SmallWidth (n a b : Nat) : Prop :=
  (n=8 ∨ n=10) ∧ a=n+2 ∧ b=n

private def P (n a r i : Nat) := coeff n n ((a:Int)-1-i+r)
private def Q (n a r i : Nat) :=
  coeff (n-r) n ((a:Int)-1-i) - coeff n (n-r) ((a:Int)-1-i)

private def rankCondition (n a r : Nat) : Prop :=
  if n < r then P n a r 2 ≠ 0
  else if r=1 ∨ r%2=0 then Q n a r (if r=n then 2 else 0) ≠ 0
  else P n a r 0 * Q n a r 2 ≠ P n a r 2 * Q n a r 0

private instance (n a r : Nat) : Decidable (rankCondition n a r) := by
  unfold rankCondition
  infer_instance

private def checked (n a : Nat) := (List.range (a-1)).all fun j =>
  decide (rankCondition n a (j+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem rows : checked 8 10 && checked 10 12 && checked 9 10 && checked 19 20 && checked 18 20 &&
    checked 38 40 := by
  decide +kernel

private theorem certificate {n a b r : Nat} (size : Width n a b ∨ SmallWidth n a b) (lo : 1 ≤ r)
    (hi : r < a) : rankCondition n a r := by
  have data := rows
  simp only [Bool.and_eq_true] at data
  obtain ⟨⟨⟨⟨⟨r8,r10⟩,r9⟩,r19⟩,r18⟩,r38⟩ := data
  have hc : checked n a = true := by
    rcases size with (⟨h,rfl,_⟩|⟨h,rfl,_⟩)|⟨h,rfl,_⟩
    · rcases h with rfl|rfl
      · exact r18
      · exact r38
    · rcases h with rfl|rfl
      · exact r9
      · exact r19
    · rcases h with rfl|rfl
      · exact r8
      · exact r10
  have hr := of_decide_eq_true
    (List.all_eq_true.mp hc (r-1) (List.mem_range.mpr (by omega)))
  rw [show r-1+1 = r by omega] at hr
  exact hr

private theorem independent {x y u v p q : Int} (det : x*v ≠ u*y)
    (h₁ : p*x + q*y = 0) (h₂ : p*u + q*v = 0) : p=0 ∧ q=0 := by
  have hp : p=0 := by
    by_cases h : p=0
    · exact h
    exfalso
    apply det
    apply Int.eq_of_mul_eq_mul_left h
    have hx := congrArg (fun z => z*v) h₁
    have hu := congrArg (fun z => z*y) h₂
    dsimp only at hx hu
    rw [Int.add_mul,Int.zero_mul,Int.mul_right_comm q y v] at hx
    rw [Int.add_mul,Int.zero_mul] at hu
    rw [← Int.mul_assoc,← Int.mul_assoc]
    omega
  refine ⟨hp,?_⟩
  rw [hp,Int.zero_mul,Int.zero_add] at h₁ h₂
  by_cases hq : q=0
  · exact hq
  have hy := (Int.mul_eq_zero.mp h₁).resolve_left hq
  have hv := (Int.mul_eq_zero.mp h₂).resolve_left hq
  exact False.elim (det (by rw [hy,hv,Int.mul_zero,Int.mul_zero]))

/- Full rank of the reflection equations at each required width.
    The lower-index hypotheses may kill one of the two unknowns. -/
private theorem reflect_rank_aux {n a b r : Nat} {p q : Int} (size : Width n a b ∨ SmallWidth n a b)
    (lo : 1 ≤ r) (hi : r < a) (pz : r=1 ∨ r%2=0 → p=0)
    (qz : n < r → q=0)
    (eq : ∀ i : Nat, i+2+2*n ≤ a+b+r →
      p * coeff n n ((a:Int)-1-i+r) +
      q * (coeff (n-r) n ((a:Int)-1-i) - coeff n (n-r) ((a:Int)-1-i)) = 0) :
    p=0 ∧ q=0 := by
  have h := certificate size lo hi
  unfold Width SmallWidth at size
  unfold rankCondition at h
  change ∀ i : Nat, i+2+2*n ≤ a+b+r → p * P n a r i + q * Q n a r i = 0 at eq
  by_cases hq : n < r
  · rw [if_pos hq] at h
    have h₂ := eq 2 (by omega)
    rw [qz hq,Int.zero_mul,Int.add_zero] at h₂
    exact ⟨(Int.mul_eq_zero.mp h₂).resolve_right h,qz hq⟩
  rw [if_neg hq] at h
  by_cases hp : r=1 ∨ r%2=0
  · rw [if_pos hp] at h
    have h₀ := eq (if r=n then 2 else 0) (by split <;> omega)
    rw [pz hp,Int.zero_mul,Int.zero_add] at h₀
    exact ⟨pz hp,(Int.mul_eq_zero.mp h₀).resolve_right h⟩
  rw [if_neg hp] at h
  exact independent h (eq 0 (by omega)) (eq 2 (by omega))

/-- Full rank of the reflection equations at each required width.
    The lower-index hypotheses may kill one of the two unknowns. -/
theorem reflect_rank {n a b r : Nat} {p q : Int} (size : Width n a b)
    (lo : 1 ≤ r) (hi : r < a) (pz : r=1 ∨ r%2=0 → p=0)
    (qz : n < r → q=0)
    (eq : ∀ i : Nat, i+2+2*n ≤ a+b+r →
      p * coeff n n ((a:Int)-1-i+r) +
      q * (coeff (n-r) n ((a:Int)-1-i) - coeff n (n-r) ((a:Int)-1-i)) = 0) :
    p=0 ∧ q=0 :=
  reflect_rank_aux (.inl size) lo hi pz qz eq

/-- The smaller even rectangles with side difference two. -/
theorem reflect_rank_small {n a b r : Nat} {p q : Int} (size : (n=8 ∨ n=10) ∧ a=n+2 ∧ b=n)
    (lo : 1 ≤ r) (hi : r < a) (pz : r=1 ∨ r%2=0 → p=0)
    (qz : n < r → q=0)
    (eq : ∀ i : Nat, i+2+2*n ≤ a+b+r →
      p * coeff n n ((a:Int)-1-i+r) +
      q * (coeff (n-r) n ((a:Int)-1-i) - coeff n (n-r) ((a:Int)-1-i)) = 0) :
    p=0 ∧ q=0 :=
  reflect_rank_aux (.inr size) lo hi pz qz eq

end Queen75.ZI
