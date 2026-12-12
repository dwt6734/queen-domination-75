import Queen75.IntRing

/-!
# Appendix B, from (B.3) to (B.4)

The first theorem uses exactly the last three displayed equations
of (B.3), retaining their outer factors P. The conclusion correlates
the signs. The second theorem uses the separate identity PU = QV to
recover V, and records the P = 0 alternative. Neither theorem assumes
the coefficient calculation that produces these equations is valid
for any particular board.
-/
namespace Queen75.ReviewB

private theorem nn (x : Int) : 0 ≤ x^2 := by
  rw [show x^2=x*x by int_ring,← Int.natAbs_mul_self]
  omega

/-- The three residuals force a common sign. In the application
Q is odd and P is even, so Q ≠ 0 and P² ≠ Q². -/
theorem signs {A B P Q U : Int} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P^2 ≠ Q^2)
    (r₁ : 0 = P*(A*(37*Q^2+U^2)-38*B*Q*U))
    (r₂ : 0 = P*(B*(37*Q^2+U^2)-38*A*Q*U))
    (r₃ : 0 = P*(19*Q^2*(A^2-B^2)+20*(P^2-Q^2)*(Q^2-U^2))) :
    (B=A ∧ U=Q) ∨ (B= -A ∧ U= -Q) := by
  have e₁ := (Int.mul_eq_zero.mp r₁.symm).resolve_left hp
  have e₂ := (Int.mul_eq_zero.mp r₂.symm).resolve_left hp
  have e₃ := (Int.mul_eq_zero.mp r₃.symm).resolve_left hp
  have q2 : Q^2 ≠ 0 := by
    rw [show Q^2=Q*Q by int_ring]
    exact Int.mul_ne_zero hq hq
  have nz : 37*Q^2+U^2 ≠ 0 := by
    have := nn Q
    have := nn U
    omega
  have ab : A^2-B^2=0 := by
    apply Int.eq_of_mul_eq_mul_left nz
    rw [Int.mul_zero]
    calc
      _ = A*(A*(37*Q^2+U^2)-38*B*Q*U) -
          B*(B*(37*Q^2+U^2)-38*A*Q*U) := by int_ring
      _ = 0 := by rw [e₁,e₂]; simp
  rw [ab,Int.mul_zero,Int.zero_add] at e₃
  have eq := (Int.mul_eq_zero.mp e₃).resolve_left
    (Int.mul_ne_zero (by decide) (show P^2-Q^2 ≠ 0 by omega))
  have u : (U-Q)*(U+Q)=0 := by
    calc
      _ = -(Q^2-U^2) := by int_ring
      _ = 0 := by simp only [eq,Int.neg_zero]
  have c := Int.mul_ne_zero (show (38:Int) ≠ 0 by decide) q2
  rcases Int.mul_eq_zero.mp u with h|h
  · have m : U=Q := by omega
    rw [m] at e₁
    have f : 38*Q^2*(A-B)=0 := by rw [← e₁]; int_ring
    have := (Int.mul_eq_zero.mp f).resolve_left c
    exact .inl ⟨by omega,m⟩
  · have m : U= -Q := by omega
    rw [m] at e₁
    have f : 38*Q^2*(A+B)=0 := by rw [← e₁]; int_ring
    have := (Int.mul_eq_zero.mp f).resolve_left c
    exact .inr ⟨by omega,m⟩

/-- The complete algebraic alternatives before horizontal reflection. -/
theorem align {A B P Q U V : Int} (hq : Q ≠ 0) (hne : P^2 ≠ Q^2)
    (pq : P*U = Q*V)
    (r₁ : 0 = P*(A*(37*Q^2+U^2)-38*B*Q*U))
    (r₂ : 0 = P*(B*(37*Q^2+U^2)-38*A*Q*U))
    (r₃ : 0 = P*(19*Q^2*(A^2-B^2)+20*(P^2-Q^2)*(Q^2-U^2))) :
    (P=0 ∧ V=0) ∨ (P≠0 ∧ ((B=A ∧ U=Q ∧ V=P) ∨ (B= -A ∧ U= -Q ∧ V= -P))) := by
  by_cases hp : P=0
  · rw [hp,Int.zero_mul] at pq
    exact .inl ⟨hp,(Int.mul_eq_zero.mp pq.symm).resolve_left hq⟩
  refine .inr ⟨hp,?_⟩
  rcases signs hp hq hne r₁ r₂ r₃ with ⟨b,u⟩|⟨b,u⟩
  · refine .inl ⟨b,u,?_⟩
    apply Int.eq_of_mul_eq_mul_left hq
    rw [← pq,u,Int.mul_comm]
  · refine .inr ⟨b,u,?_⟩
    apply Int.eq_of_mul_eq_mul_left hq
    rw [← pq,u]
    int_ring

/-- The first two residuals alone would allow U = 37 Q.
The last residual rules out this example. -/
theorem third_is_needed :
    let A : Int := 1
    let B : Int := 1
    let P : Int := 2
    let Q : Int := 1
    let U : Int := 37
    P ≠ 0 ∧ Q ≠ 0 ∧ P^2 ≠ Q^2 ∧
    0 = P*(A*(37*Q^2+U^2)-38*B*Q*U) ∧
    0 = P*(B*(37*Q^2+U^2)-38*A*Q*U) ∧
    0 ≠ P*(19*Q^2*(A^2-B^2)+20*(P^2-Q^2)*(Q^2-U^2)) ∧
    U ≠ Q ∧ U ≠ -Q := by decide +kernel

end Queen75.ReviewB
