import Queen75.FourPieces

/-!
Part IV.1. The profile hypotheses of SelectedGrid suffice for the
ordered residue splits and the two directional counts on the larger
parts of the mixed-parity 19 by 19 grid, before any reflection.
-/
namespace Queen75.Four
open Queen75.Spacing Queen75.Unpaired

/-- Each parity class uses both residues. A missing part on one axis
forces too many labels across the two bundles, and two missing parts
would require at least 34 labels from a bundle supplying at most 29. -/
theorem FourBounds.positive {x y t r d s u v : Nat}
    (h : FourBounds x y t r d s u v) (hx : 18 ≤ x+t) (hy : 18 ≤ y+r) :
    0 < x ∧ 0 < y ∧ 0 < t ∧ 0 < r := by
  have h1 := h.direct.frame
  have h2 := h.opposite.frame
  have h3 := h.mixedX.frame
  have h4 := h.mixedY.frame
  have hn := h.lower
  have hm := h.upper
  have hd := h.differences
  have hs := h.sums
  omega

/-- Average the perimeter bounds on the two opposite rectangles. -/
theorem FourBounds.average {x y t r d s u v : Nat}
    (h : FourBounds x y t r d s u v) (hx : 18 ≤ x+t) (hy : 18 ≤ y+r) :
    16 ≤ d+s ∧ 16 ≤ u+v := by
  obtain ⟨a,b,c,e⟩ := h.positive hx hy
  have h1 := h.direct.frame a b
  have h2 := h.opposite.frame c e
  have h3 := h.mixedX.frame c b
  have h4 := h.mixedY.frame a e
  omega

/-- The two larger pieces of a 19 by 19 grid must have the same
size. At 11 by 10, the two bundles would need 20 and 19 labels. -/
theorem FourBounds.ordered {x y t r d s u v : Nat}
    (h : FourBounds x y t r d s u v) (hx : x+t = 19) (hy : y+r = 19)
    (ox : t ≤ x) (oy : r ≤ y) : x = y ∧ (x = 10 ∨ x = 11) := by
  obtain ⟨a,b,c,e⟩ := h.positive (by omega) (by omega)
  have h1 := h.direct.frame a b
  have h3 := h.mixedX.frame c b
  have h4 := h.mixedY.frame a e
  have hd := h.differences
  have hs := h.sums
  have xx : x = 10 ∨ x = 11 := by omega
  have yy : y = 10 ∨ y = 11 := by omega
  refine ⟨?_,xx⟩
  rcases xx with hX|hX <;> rcases yy with hY|hY
  · omega
  · have h5 := h.direct.strict (by rw [hX,hY]; decide)
    have h6 := h.mixedX.strict (by rw [show t = 9 by omega,hY]; decide)
    omega
  · have h5 := h.direct.strict (by rw [hX,hY]; decide)
    have h6 := h.mixedY.strict (by rw [hX,show r = 9 by omega]; decide)
    omega
  · omega
def Allowed (x d s : Nat) : Prop :=
  (x = 10 ∧ ((d = 9 ∧ s = 9) ∨ (d = 10 ∧ s = 10))) ∨
  ((x = 10 ∨ x = 11) ∧ ((d = 9 ∧ s = 11) ∨ (d = 11 ∧ s = 9)))

structure Split (qs : List Cell) (i j a b : Nat) : Prop where
  ax : a%2 = i
  by' : b%2 = j
  smallX : a < 4
  smallY : b < 4
  equal : (piece (cols qs i) a).length = (piece (rows qs j) b).length
  equalMinor : (piece (cols qs i) (a+2)).length = (piece (rows qs j) (b+2)).length
  sizes : ((piece (cols qs i) a).length = 10 ∧ (piece (cols qs i) (a+2)).length = 9) ∨
    ((piece (cols qs i) a).length = 11 ∧ (piece (cols qs i) (a+2)).length = 8)
  counts : Allowed (piece (cols qs i) a).length
    (diffs (colour qs 1) a b).length (sums (colour qs 1) a b).length
  covered : Covered (piece (cols qs i) a) (piece (rows qs j) b)
    (diffs (colour qs 1) a b) (sums (colour qs 1) a b)


theorem FourBounds.allowed {x y t r d s u v : Nat}
    (h : FourBounds x y t r d s u v) (hx : x+t = 19) (hy : y+r = 19)
    (ox : t ≤ x) (oy : r ≤ y) (hp : (d+s)%2 = 0)
    (hdv : 16 ≤ d+v) (hus : 16 ≤ u+s) : Allowed x d s := by
  obtain ⟨a,b,c,e⟩ := h.positive (by omega) (by omega)
  have h1 := h.direct.frame a b
  have h4 := h.mixedY.frame a e
  have hd := h.differences
  have hs := h.sums
  obtain ⟨he,hx'⟩ := h.ordered hx hy ox oy
  have odd := h.direct.odd he (by omega)
  unfold Allowed
  rcases hx' with hh|hh
  · have h5 := h.mixedY.strict (by rw [hh,show r = 9 by omega]; decide)
    omega
  · omega

/-- Changing the reference on both axes by one preserves the selected
difference residue and exchanges the two sum residues. -/
theorem other_labels (gs : List Cell) (a b : Nat) :
    diffs gs (a+1) (b+1) = diffs gs a b ∧
    sums gs (a+1) (b+1) = sums gs a (b+2) ∧
    diffs gs (a+1) (b+1+2) = diffs gs a (b+2) ∧
    sums gs (a+1) (b+1+2) = sums gs a b := by
  simp only [diffs,sums,pick]
  rw [show ((↑(b+1 : Nat):Int) - ↑(a+1 : Nat))%4 = ((b:Int)-a)%4 by omega,
      show ((↑(b+1 : Nat):Int) + ↑(a+1 : Nat))%4 = ((↑(b+2 : Nat):Int)+a)%4 by omega,
      show ((↑(b+1+2 : Nat):Int) - ↑(a+1 : Nat))%4 = ((↑(b+2 : Nat):Int)-a)%4 by omega,
      show ((↑(b+1+2 : Nat):Int) + ↑(a+1 : Nat))%4 = ((b:Int)+a)%4 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem colour_sizes {qs : List Cell} {i j : Nat} (sel : SelectedGrid qs i j) :
    (colour qs 0).length = 19 ∧ (colour qs 1).length = 19 := by
  obtain ⟨a,b⟩ := group_lengths qs
  have hij := sel.opposite
  have g := sel.matching
  have g' := sel.complementary
  change (byParity squareSum qs 0).length = 19 ∧ (byParity squareSum qs 1).length = 19
  rw [a,b,sel.equalEven,sel.equalOdd]
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem selected_supply {qs : List Cell} {i j a b : Nat} (sel : SelectedGrid qs i j)
    (ha : a%2 = i) (hb : b%2 = j) :
    ((diffs (colour qs 1) a b).length + (sums (colour qs 1) a b).length)%2 = 0 := by
  have hij := sel.opposite
  have h : ∀ p ∈ colour qs 1, (p.1+p.2)%2 = (a+b)%2 := by
    intro p hp
    have he : (p.1+p.2)%2 = 1 := beq_iff_eq.mp (List.mem_filter.mp hp).2
    omega
  have g := colour_group qs i j
  rw [show (i+j)%2 = 1 by omega] at g
  have hs := supply a b h
  rw [ha,hb,g,sel.matching,(colour_sizes sel).2] at hs
  omega

/-- Each bundle in the complementary grid has at least sixteen labels,
even when the chosen references do not pick the larger pieces there. -/
theorem complementary_supply {qs : List Cell} {i j a b : Nat}
    (sel : SelectedGrid qs i j) (ha : a%2 = i) (hb : b%2 = j) :
    16 ≤ (diffs (colour qs 1) a b).length + (sums (colour qs 1) a (b+2)).length ∧
    16 ≤ (diffs (colour qs 1) a (b+2)).length + (sums (colour qs 1) a b).length := by
  have hij := sel.opposite
  have ha' : (a+1)%2 = j := by omega
  have hb' : (b+1)%2 = i := by omega
  have fb := four_bounds ha' hb' (k := 1) (by omega) (colour_sizes sel).2
    (Nat.le_of_eq sel.complementary) sel.otherCovered
  have hx : 18 ≤ (cols qs j).length := by
    change 18 ≤ vc qs j
    rcases sel.profile with h|h|h <;> omega
  have hy : 18 ≤ (rows qs i).length := by
    change 18 ≤ vr qs i
    rcases sel.profile with h|h|h <;> omega
  have he := fb.average (by unfold cols; rw [piece_total ha' (lines_parity _ _)]; exact hx)
    (by unfold rows; rw [piece_total hb' (lines_parity _ _)]; exact hy)
  obtain ⟨dd,ss,dd',ss'⟩ := other_labels (colour qs 1) a b
  rw [dd,ss,dd',ss'] at he
  exact he

/-- For the ordered larger parts, the only sizes are 10 by 10 and
11 by 11. At size 11 the two lists have lengths 9 and 11 in either
order. At size 10 the equal pairs 9,9 and 10,10 are also allowed. -/
theorem split_of_ordered {qs : List Cell} {i j a b : Nat} (sel : SelectedGrid qs i j)
    (ha : a%2 = i) (hb : b%2 = j) (sa : a < 4) (sb : b < 4)
    (ox : (piece (cols qs i) (a+2)).length ≤ (piece (cols qs i) a).length)
    (oy : (piece (rows qs j) (b+2)).length ≤ (piece (rows qs j) b).length) :
    Split qs i j a b := by
  have hij := sel.opposite
  have fb := four_bounds ha hb (k := 1) (by omega) (colour_sizes sel).2
    (by rw [sel.matching]; decide) sel.covered
  have hx : (piece (cols qs i) a).length + (piece (cols qs i) (a+2)).length = 19 :=
    (piece_total ha (lines_parity (qs.map Prod.fst) i)).trans sel.columns
  have hy : (piece (rows qs j) b).length + (piece (rows qs j) (b+2)).length = 19 :=
    (piece_total hb (lines_parity (qs.map Prod.snd) j)).trans sel.rows
  obtain ⟨he,hs⟩ := fb.ordered hx hy ox oy
  obtain ⟨dv,us⟩ := complementary_supply sel ha hb
  exact ⟨ha,hb,sa,sb,he,by omega,by omega,
    fb.allowed hx hy ox oy (selected_supply sel ha hb) dv us,piece_cover sel.covered a b⟩

theorem selected_mod_four {qs : List Cell} {i j : Nat} (sel : SelectedGrid qs i j) :
    ∃ a b, Split qs i j a b := by
  have h := sel.opposite
  obtain ⟨a,ha,sa,ox⟩ := order_pieces (qs.map Prod.fst) i (by omega)
  obtain ⟨b,hb,sb,oy⟩ := order_pieces (qs.map Prod.snd) j (by omega)
  exact ⟨a,b,split_of_ordered sel ha hb sa sb ox oy⟩

/-- Every residue modulo four occurs on each vacant axis, including
the two complementary classes of size 18 or 19. -/
theorem all_residues {qs : List Cell} {i j : Nat} (sel : SelectedGrid qs i j)
    (a : Nat) : 0 < (piece (cols qs (a%2)) a).length ∧
      0 < (piece (rows qs (a%2)) a).length := by
  have ij := sel.opposite
  have use (u v : Nat) (hu : 18 ≤ vc qs u) (hv : 18 ≤ vr qs v)
      (h : u+v = 1) (g : (cellGroup qs u v).length ≤ 10)
      (cov : GridCovered (cols qs u) (rows qs v) (colour qs 1))
      (x y : Nat) (hx : x%2 = u) (hy : y%2 = v) :
      0 < (piece (cols qs u) x).length ∧ 0 < (piece (rows qs v) y).length := by
    have f := four_bounds hx hy (k := 1) (by omega) (colour_sizes sel).2 g cov
    obtain ⟨p,q,_⟩ := f.positive
      (by unfold cols; rw [piece_total hx (lines_parity _ _)]; exact hu)
      (by unfold rows; rw [piece_total hy (lines_parity _ _)]; exact hv)
    exact ⟨p,q⟩
  have hv : 18 ≤ vc qs j ∧ 18 ≤ vr qs i := by
    rcases sel.profile with h|h|h <;> omega
  have first := use i j (by rw [sel.columns]; decide) (by rw [sel.rows]; decide)
    ij (by rw [sel.matching]; decide) sel.covered
  have other := use j i hv.1 hv.2 (by omega)
    (Nat.le_of_eq sel.complementary) sel.otherCovered
  rcases (show a%2 = i ∨ a%2 = j by omega) with ha|ha
  · rw [ha]
    exact ⟨(first a j ha (by omega)).1,(other j a (by omega) ha).2⟩
  · rw [ha]
    exact ⟨(other a i ha (by omega)).1,(first i a (by omega) ha).2⟩

end Queen75.Four
