import Queen75.FourRepeat

/-!
# Simultaneous residue counts in all four parity products

The 11+8 split can be ruled out before using any positive-order
moment. For fixed counts in one colour the other colour has to
meet eight rectangle tests with just two free label counts.
-/
namespace Queen75.Four
open Queen75.Spacing Queen75.Unpaired

def fits (x y d s : Nat) : Bool :=
  decide (x + y < d+s+2) ||
    (x+y == d+s+2 && coeff d s ((x:Int)-1) == 0)

theorem Bounds.fits {x y d s : Nat} (h : Bounds x y d s)
    (px : 0 < x) (py : 0 < y) : Four.fits x y d s = true := by
  simp only [Four.fits,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have := h.frame px py
  by_cases e : x+y = d+s+2
  · exact .inr ⟨e,h.tight px py e⟩
  · exact .inl (by omega)

def box (x y t r d s : Nat) : Bool :=
  fits x y d s && fits t r d s && fits t y (19-d) (19-s) && fits x r (19-d) (19-s)

theorem FourBounds.box {x y t r d s u v : Nat} (h : FourBounds x y t r d s u v)
    (hx : 18 ≤ x+t) (hy : 18 ≤ y+r) : Four.box x y t r d s = true := by
  obtain ⟨a,b,c,e⟩ := h.positive hx hy
  have := h.differences
  have := h.sums
  unfold Four.box
  rw [show 19-d = u by omega,show 19-s = v by omega]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h.direct.fits a b,h.opposite.fits c e⟩,h.mixedX.fits c b⟩,h.mixedY.fits a e⟩

def countTest (x d s : Nat) : Bool :=
  (List.range 19).all fun m => (List.range 19).all fun n =>
    !box m n (18-m) (18-n) d (19-s) ||
    (List.range 20).all fun u => (List.range 20).all fun v =>
    !box x n (19-x) (18-n) u v || !box m x (18-m) (19-x) (19-u) v ||
    decide (x = 10 ∧ 8 ≤ m ∧ m ≤ 10 ∧ 8 ≤ n ∧ n ≤ 10 ∧
      9 ≤ u ∧ u ≤ 10 ∧ 9 ≤ v ∧ v ≤ 10 ∧
      ((d = 9 ∧ m+n=18) ∨ (s = 9 ∧ m=n)))

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
theorem countsA : countTest 11 9 11 = true := by decide +kernel
theorem countsB : countTest 11 11 9 = true := by decide +kernel
theorem countsC : countTest 10 9 11 = true := by decide +kernel
theorem countsD : countTest 10 11 9 = true := by decide +kernel

end Queen75.Four
