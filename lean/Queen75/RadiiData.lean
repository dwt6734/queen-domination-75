import Std

namespace Queen75.Radii

/-- The positive halves of a symmetric square and its label set. -/
structure Valid (xs ks : List Nat) : Prop where
  lx : xs.length = 10
  lk : ks.length = 9
  sx : xs.Pairwise (· < ·)
  sk : ks.Pairwise (· < ·)
  bx : ∀ x ∈ xs, 0 < x ∧ x ≤ 37
  bk : ∀ k ∈ ks, 0 < k ∧ k ≤ 74
  px : ∀ x ∈ xs, ∀ y ∈ xs, x%2 = y%2
  pk : ∀ k ∈ ks, k%2 = 0
  cov : ∀ x ∈ xs, ∀ y ∈ xs, y < x → x-y ∈ ks ∨ x+y ∈ ks

/-- Restore both signs of each positive radius. -/
def signs (xs : List Nat) : List Int :=
  xs.map Int.ofNat ++ xs.map (fun x : Nat => -(x:Int))

end Queen75.Radii
