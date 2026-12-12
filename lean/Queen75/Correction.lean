import Std

/-!
Arithmetic of Part II.8.1, in row coordinates translated by -z.
This file checks the contribution of the extra accounting row and the
contradiction from the stated moment identities. The geometric hypotheses
and the derivation of those identities are in the accompanying paper.
All denominators are cleared before applying integer arithmetic.
-/
namespace Queen75

/-- PA and PB are the sums of the two label lists, PR and PT those of
the row sets. Here PB = PT follows from F_B = T. -/
theorem accounting_row (PA PB PR PT a A star : Int)
    (balance : star = PA + PB - PR - PT)
    (left : PA = PR + a * A) (right : PB = PT) :
    star = a * A := by omega

/-- Parameter reduction from the omitted radius, the sign choices
and the sum identity (15) when F_B = T. -/
theorem short_span_parameters (A B a h s z : Int)
    (lo : 19 ≤ B) (ord : B < A) (hi : A ≤ 37)
    (hp : 0 < h) (hb : h < B) (hv : h = A - 19 ∨ h = 57 - A)
    (sa : a = 1 ∨ a = -1) (ss : s = 1 ∨ s = -1)
    (eq : 75*z = (4-2*s)*h - a*A) :
    A = 27 ∧ h = 8 ∧ a = -1 ∧ s = -1 ∧ z = 1 := by
  rcases sa with rfl | rfl <;> rcases ss with rfl | rfl <;>
      simp only [Int.sub_mul, Int.mul_assoc] at eq <;> omega

/-- X, T, LA and LB denote N(K_B), N(T), N(L_A), N(L_B).
For A = 27, h = 8, a = s = -1 the extra row is -27.
Consequently the correction to M is -368. -/
theorem corrected_moment (B X T LA LB M : Int)
    (ha : (27-B)*LA = 27*(T+(B-19)*(B-19)) - B*(X-64) + 19*27*B*(27-B))
    (hb : (27-B)*LB = 27*(X-2*B*B) - B*T + 18*27*B*(27-B))
    (hm : M = LA + LB - (X-64) - T - 27*27) :
    (27-B)*(M - 972*B + 368) = (27+B)*64 - 54*B*B := by
  subst M
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc] at *
  rw [Int.mul_left_comm B 972 B]
  omega

/-- Bound on X_2 in (15) from the ten spaced radii. -/
def radiusBound (A : Int) : Int :=
  4 * ((List.range 10).map fun (i : Nat) => (A-2*(i : Int))*(A-2*(i : Int))).sum

/-- Conditional arithmetic exclusion for the branch with w = 2B and
Ω < A+B. The last hypothesis combines (11) and (12) after multiplication
by 380. It does not require an integral value of S. -/
theorem short_span_impossible
    (A B a h s z PA PB PR PT star X T LA LB M X2 : Int)
    (lo : 19 ≤ B) (ord : B < A) (hi : A ≤ 37)
    (hp : 0 < h) (hb : h < B) (hv : h = A - 19 ∨ h = 57 - A)
    (sa : a = 1 ∨ a = -1) (ss : s = 1 ∨ s = -1)
    (balance : star = PA + PB - PR - PT)
    (left : PA = PR + a*A) (right : PB = PT)
    (sumB : PB = (s-1)*h) (sumT : PT = -75*z + (3-s)*h - a*A)
    (ma : (A-B)*LA = A*(T+(a*(A-B)-s*h)*(a*(A-B)-s*h))
          - B*(X-h*h) + 19*A*B*(A-B))
    (mb : (A-B)*LB = A*(X-2*B*B) - B*T + 18*A*B*(A-B))
    (hm : M = LA + LB - (X-h*h) - T - star*star)
    (upper : X2 ≤ radiusBound A) (lower : 380*70300 ≤ 1083*X2 + 360*M) :
    False := by
  have eq : 75*z = (4-2*s)*h - a*A := by
    simp only [Int.sub_mul, Int.mul_assoc] at sumB sumT ⊢
    omega
  have row := accounting_row PA PB PR PT a A star balance left right
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ :=
    short_span_parameters A B a h s z lo ord hi hp hb hv sa ss eq
  have st : star = -27 := by omega
  have diff : (-1 : Int)*(27-B)-(-1)*8 = B-19 := by omega
  rw [diff] at ma
  rw [st] at hm
  have id := corrected_moment B X T LA LB M ma mb hm
  have b2 : 19*19 ≤ B*B := Int.mul_le_mul lo lo (by decide) (by omega)
  have rb : radiusBound 27 = 14280 := by decide
  have bound : M - 972*B + 368 < 0 := by
    by_cases hn : 0 ≤ M - 972*B + 368
    · have mul := Int.mul_nonneg (show 0 ≤ 27-B by omega) hn
      rw [id] at mul
      rw [Int.mul_assoc 54 B B] at mul
      omega
    · omega
  omega

end Queen75
