import Queen75.FourSplit

/-! An alternative short argument for IV.1.2. In the complementary
19 by 18 grid one bundle cannot have counts 8,9. At least one of its
opposite rectangles would require equality. The polynomial
(1-z²)^8 (1 ± z) has no vanishing coefficient in degrees 0 through 17. -/

namespace Queen75.Four
open Queen75.Spacing Queen75.Unpaired

private theorem adjacent (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 18) :
    coeff 8 9 ((x:Int)-1) ≠ 0 ∧ coeff 9 8 ((x:Int)-1) ≠ 0 := by
  have table : (List.range 18).all (fun k =>
      decide (coeff 8 9 (k:Int) ≠ 0 ∧ coeff 9 8 (k:Int) ≠ 0)) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp table (x-1) (List.mem_range.mpr (by omega)))
  rw [show (x:Int)-1 = ((x-1 : Nat):Int) by omega]
  exact h

theorem Bounds.adjacent_short {x y d s : Nat} (h : Bounds x y d s)
    (px : 0 < x) (py : 0 < y)
    (hs : (d = 8 ∧ s = 9) ∨ (d = 9 ∧ s = 8)) : x+y ≤ 18 := by
  have b := h.frame px py
  have z := h.tight px py
  by_cases ht : x+y = d+s+2
  · have nz := adjacent x px (by omega)
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (nz.1 (z ht)).elim
    · exact (nz.2 (z ht)).elim
  · omega

theorem FourBounds.no_adjacent {x y t r d s u v : Nat}
    (h : FourBounds x y t r d s u v) (hx : 18 ≤ x+t) (hy : 18 ≤ y+r)
    (total : 37 ≤ x+t+y+r) :
    ¬((d = 8 ∧ s = 9) ∨ (d = 9 ∧ s = 8)) ∧
    ¬((u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 8)) := by
  obtain ⟨a,b,c,e⟩ := h.positive hx hy
  constructor
  · intro he
    have h1 := h.direct.adjacent_short a b he
    have h2 := h.opposite.adjacent_short c e he
    omega
  · intro he
    have h1 := h.mixedX.adjacent_short c b he
    have h2 := h.mixedY.adjacent_short a e he
    omega

private theorem match_counts {x d s u v : Nat}
    (h : Allowed x d s) (hd : d+u = 19) (hs : s+v = 19)
    (no : ¬((d = 8 ∧ v = 9) ∨ (d = 9 ∧ v = 8)) ∧
          ¬((u = 8 ∧ s = 9) ∨ (u = 9 ∧ s = 8))) :
    x = 10 ∧ d = s ∧ (d = 9 ∨ d = 10) := by
  unfold Allowed at h
  omega

/-- In either orientation with one repetition, the selected grid has
two splits 10+9. The two lists at the larger rectangle have equal
length, either nine or ten. -/
theorem repeated_split {qs : List Cell} {i j a b : Nat} (sel : SelectedGrid qs i j)
    (sp : Split qs i j a b) (rep : vc qs j = 19 ∨ vr qs i = 19) :
    (piece (cols qs i) a).length = 10 ∧
    (diffs (colour qs 1) a b).length = (sums (colour qs 1) a b).length ∧
    ((diffs (colour qs 1) a b).length = 9 ∨ (diffs (colour qs 1) a b).length = 10) := by
  have hij := sel.opposite
  have ha := sp.ax
  have hb := sp.by'
  have ha' : (a+1)%2 = j := by omega
  have hb' : (b+1)%2 = i := by omega
  have f := four_bounds ha hb (k := 1) (by omega) (colour_sizes sel).2
    (by rw [sel.matching]; decide) sel.covered
  apply match_counts sp.counts f.differences f.sums
  have fb := four_bounds ha' hb' (k := 1) (by omega) (colour_sizes sel).2
    (Nat.le_of_eq sel.complementary) sel.otherCovered
  have hx : (piece (cols qs j) (a+1)).length + (piece (cols qs j) (a+1+2)).length =
      vc qs j := piece_total ha' (lines_parity (qs.map Prod.fst) j)
  have hy : (piece (rows qs i) (b+1)).length + (piece (rows qs i) (b+1+2)).length =
      vr qs i := piece_total hb' (lines_parity (qs.map Prod.snd) i)
  have h : 18 ≤ vc qs j ∧ 18 ≤ vr qs i := by
    rcases sel.profile with h|h|h <;> omega
  have no := fb.no_adjacent (by omega) (by omega) (by omega)
  obtain ⟨dd,ss,dd',ss'⟩ := other_labels (colour qs 1) a b
  rw [dd,ss,dd',ss'] at no
  exact no

end Queen75.Four
