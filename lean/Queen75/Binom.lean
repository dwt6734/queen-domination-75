import Std

/-!
The coefficients of powers of x^2 - 1. We use the factorial quotient so
the kernel can evaluate a single coefficient without expanding a Pascal
recursion tree. The proof of `bin_fac` establishes exact divisibility by
induction, after which `bin_succ` and `bin_ratio` are integer identities.
-/
namespace Queen75.Interp

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private def bin (n j : Nat) : Nat :=
  if n < j then 0 else fac n / (fac j * fac (n-j))

/-- Coefficient of x^k in (x^2 - 1)^n, extended by zero to negative k. -/
def K (n : Nat) (k : Int) : Int :=
  if k < 0 ∨ k % 2 = 1 then 0
  else
    let j := (k/2).toNat
    if ((n : Int) - k/2) % 2 = 0 then (bin n j : Int) else -(bin n j : Int)

private theorem fac_succ (n : Nat) : fac (n+1) = (n+1) * fac n := rfl

private theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem bin_zero (n : Nat) : bin n 0 = 1 := by
  simp [bin,fac,Nat.div_self (fac_pos n)]

private theorem bin_diag (n : Nat) : bin n n = 1 := by
  simp [bin,fac,Nat.div_self (fac_pos n)]

private theorem bin_gt (n j : Nat) (h : n < j) : bin n j = 0 := by
  simp [bin,h]

private theorem bin_step (n j : Nat) (h : j < n)
    (u : fac j * fac (n-j) * bin n j = fac n)
    (v : fac (j+1) * fac (n-(j+1)) * bin n (j+1) = fac n) :
    fac (j+1) * fac (n-j) * (bin n j + bin n (j+1)) = fac (n+1) := by
  have e : fac (n-j) = (n-j) * fac (n-(j+1)) := by
    have f : n-j = (n-(j+1))+1 := by omega
    exact (congrArg fac f).trans <| by rw [fac, ← f]
  rw [Nat.mul_add]
  calc
    _ = (j+1) * (fac j * fac (n-j) * bin n j)
        + (n-j) * (fac (j+1) * fac (n-(j+1)) * bin n (j+1)) := by
      congr 1
      · rw [fac_succ j]
        ac_rfl
      · rw [e]
        ac_rfl
    _ = fac (n+1) := by
      rw [u, v, ← Nat.add_mul, show j+1+(n-j) = n+1 by omega, fac_succ n]

private theorem bin_fac (n j : Nat) (h : j ≤ n) :
    fac j * fac (n-j) * bin n j = fac n := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => simp [bin_zero,fac]
    | succ j =>
      by_cases h' : j = n
      · subst j
        simp [bin_diag,fac]
      have lt : j < n := by omega
      have s := bin_step n j lt (ih j (by omega)) (ih (j+1) (by omega))
      have b : bin (n+1) (j+1) = bin n j + bin n (j+1) := by
        rw [bin, if_neg (by omega), Nat.succ_sub_succ_eq_sub]
        exact Nat.div_eq_of_eq_mul_right (Nat.mul_pos (fac_pos _) (fac_pos _)) s.symm
      rw [b, Nat.succ_sub_succ_eq_sub]
      exact s

private theorem bin_succ (n j : Nat) : bin (n+1) (j+1) = bin n j + bin n (j+1) := by
  by_cases lt : j < n
  · have s := bin_step n j lt (bin_fac n j (by omega)) (bin_fac n (j+1) (by omega))
    rw [bin, if_neg (by omega), Nat.succ_sub_succ_eq_sub]
    exact Nat.div_eq_of_eq_mul_right (Nat.mul_pos (fac_pos _) (fac_pos _)) s.symm
  by_cases eq : j = n
  · subst j
    rw [bin_diag, bin_diag, bin_gt n (n+1) (by omega), Nat.add_zero]
  rw [bin_gt (n+1) _ (by omega), bin_gt n j (by omega), bin_gt n _ (by omega)]

private theorem bin_ratio (n j : Nat) :
    (j+1) * bin (n+1) (j+1) = (n+1) * bin n j := by
  by_cases h : j ≤ n
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (fac_pos j) (fac_pos (n-j)))
    calc
      _ = fac (j+1) * fac (n+1-(j+1)) * bin (n+1) (j+1) := by
        rw [Nat.succ_sub_succ_eq_sub, fac_succ j]
        ac_rfl
      _ = (n+1) * (fac j * fac (n-j) * bin n j) := by
        rw [bin_fac n j h, bin_fac _ _ (by omega), fac_succ n]
      _ = _ := by ac_rfl
  rw [bin_gt (n+1) _ (by omega), bin_gt n j (by omega), Nat.mul_zero, Nat.mul_zero]

theorem K_odd (n : Nat) (k : Int) (h : k%2 = 1) : K n k = 0 := by
  simp [K,h]

theorem K_neg (n : Nat) (k : Int) (h : k < 0) : K n k = 0 := by
  simp [K,h]

theorem K_gt (n : Nat) (k : Int) (h : 2 * (n : Int) < k) : K n k = 0 := by
  by_cases odd : k % 2 = 1
  · exact K_odd n k odd
  have lt : n < (k/2).toNat := by omega
  simp [K,bin_gt n _ lt]

theorem K_zero (k : Int) : K 0 k = if k = 0 then 1 else 0 := by
  by_cases z : k = 0
  · subst k
    rfl
  rw [if_neg z]
  rcases Int.lt_or_gt_of_ne z with a|a
  · exact K_neg _ _ a
  exact K_gt _ _ (by omega)

private theorem K_even (n j : Nat) : K n (2 * (j : Int)) =
    if ((n : Int) - j) % 2 = 0 then (bin n j : Int) else -(bin n j : Int) := by
  have e : (2 * (j : Int)) / 2 = (j : Int) := by omega
  rw [K, if_neg (by omega)]
  simp [e]

private theorem even_pos (k : Int) (h : 0 < k) (e : k % 2 ≠ 1) :
    ∃ j : Nat, k = 2 * ((j+1 : Nat) : Int) := by
  exact ⟨(k/2-1).toNat, by omega⟩

theorem K_ne (n : Nat) (k : Int) (lo : 0 ≤ k) (hi : k ≤ 2 * (n : Int))
    (even : k%2 = 0) : K n k ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Nat, k = 2 * (j : Int) := ⟨(k/2).toNat, by omega⟩
  have nz : bin n j ≠ 0 := by
    intro hn
    have hf := bin_fac n j (by omega)
    have hp := fac_pos n
    rw [hn, Nat.mul_zero] at hf
    omega
  rw [K_even]
  split <;> omega

/-- Pascal's identity with the alternating signs of the expansion. -/
theorem K_succ (n : Nat) (k : Int) : K (n+1) k = K n (k-2) - K n k := by
  by_cases neg : k < 0
  · rw [K_neg _ _ neg, K_neg n (k-2) (by omega), K_neg n _ neg, Int.sub_zero]
  by_cases odd : k % 2 = 1
  · rw [K_odd _ _ odd, K_odd n (k-2) (by omega), K_odd n _ odd, Int.sub_zero]
  by_cases z : k = 0
  · subst k
    rw [K_neg n (0-2) (by omega)]
    simp only [K, show ¬(0 < (0:Int) ∨ 0%2 = (1:Int)) by omega, if_false]
    simp only [Int.zero_ediv, Int.toNat_zero, bin_zero, Int.sub_zero, Int.ofNat_add,
      Int.ofNat_one]
    split <;> split <;> omega
  obtain ⟨j,rfl⟩ := even_pos k (by omega) odd
  rw [show 2 * ((j+1 : Nat) : Int) - 2 = 2 * (j : Int) by omega, K_even, K_even,
    K_even, bin_succ, Int.ofNat_add (bin n j)]
  split <;> split <;> split <;> omega

/-- The derivative coefficient identity. -/
theorem K_ratio (n : Nat) (k : Int) (h : 0 < k) :
    k * K n k = 2 * (n : Int) * K (n-1) (k-2) := by
  cases n with
  | zero =>
    rw [K_gt _ _ (by omega)]
    simp
  | succ n =>
    by_cases odd : k % 2 = 1
    · rw [K_odd _ _ odd, K_odd _ (k-2) (by omega), Int.mul_zero, Int.mul_zero]
    obtain ⟨j,rfl⟩ := even_pos k h odd
    have e : ((n+1 : Nat) : Int) - ((j+1 : Nat) : Int) = (n : Int) - j := by omega
    have r := congrArg Int.ofNat (bin_ratio n j)
    change (↑((j + 1) * bin (n + 1) (j + 1)) : Int) =
      ↑((n + 1) * bin n j) at r
    rw [Int.ofNat_mul, Int.ofNat_mul] at r
    rw [show 2 * ((j+1 : Nat) : Int) - 2 = 2 * (j : Int) by omega, Nat.succ_sub_one,
      K_even, K_even, e, Int.mul_assoc, Int.mul_assoc]
    split
    · rw [r]
    · rw [Int.mul_neg, Int.mul_neg _ (bin n j : Int), r]

end Queen75.Interp
