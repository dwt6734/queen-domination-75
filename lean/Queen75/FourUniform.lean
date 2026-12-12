import Queen75.FourTest

namespace Queen75.Four
open Queen75.Spacing Queen75.Unpaired

theorem simultaneous {x d s m n u v : Nat} (sz : x = 10 ∨ x = 11)
    (lab : (d = 9 ∧ s = 11) ∨ (d = 11 ∧ s = 9))
    (mx : m ≤ 18) (ny : n ≤ 18) (ud : u ≤ 19) (vs : v ≤ 19)
    (o : box m n (18-m) (18-n) d (19-s))
    (c : box x n (19-x) (18-n) u v)
    (r : box m x (18-m) (19-x) (19-u) v) :
    x = 10 ∧ 8 ≤ m ∧ m ≤ 10 ∧ 8 ≤ n ∧ n ≤ 10 ∧
      9 ≤ u ∧ u ≤ 10 ∧ 9 ≤ v ∧ v ≤ 10 ∧
      ((d = 9 ∧ m+n=18) ∨ (s = 9 ∧ m=n)) := by
  have h : countTest x d s := by
    rcases sz with rfl|rfl <;> rcases lab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact countsC
    · exact countsD
    · exact countsA
    · exact countsB
  have h := List.all_eq_true.mp (List.all_eq_true.mp h m (List.mem_range.mpr (by omega)))
    n (List.mem_range.mpr (by omega))
  simp only [o,Bool.not_true,Bool.false_or] at h
  have h := List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr (by omega)))
    v (List.mem_range.mpr (by omega))
  simpa only [c,r,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem crossed_labels (gs : List Cell) (a b : Nat) :
    diffs gs (a+1) b = diffs gs a (b+1+2) ∧
    sums gs (a+1) b = sums gs a (b+1) := by
  simp only [diffs,sums,pick]
  rw [show ((b:Int) - ↑(a+1 : Nat))%4 = ((↑(b+1+2 : Nat):Int)-a)%4 by omega,
      show ((b:Int) + ↑(a+1 : Nat))%4 = ((↑(b+1 : Nat):Int)+a)%4 by omega]
  exact ⟨rfl,rfl⟩

variable {qs : List Cell} {i j a b : Nat}

def Unequal (qs : List Cell) (a b : Nat) : Prop :=
  let d := (diffs (colour qs 1) a b).length
  let s := (sums (colour qs 1) a b).length
  (d=9 ∧ s=11) ∨ (d=11 ∧ s=9)

def ReducedUnequal (qs : List Cell) (i j a b : Nat) : Prop :=
  let m := (piece (cols qs j) (a+1)).length
  let n := (piece (rows qs i) (b+1)).length
  let u := (diffs (colour qs 0) a (b+1)).length
  let v := (sums (colour qs 0) a (b+1)).length
  (piece (cols qs i) a).length = 10 ∧ 8 ≤ m ∧ m ≤ 10 ∧ 8 ≤ n ∧ n ≤ 10 ∧
    9 ≤ u ∧ u ≤ 10 ∧ 9 ≤ v ∧ v ≤ 10 ∧
    (((diffs (colour qs 1) a b).length = 9 ∧ m+n=18) ∨
    ((sums (colour qs 1) a b).length = 9 ∧ m=n))

theorem Split.smaller (sp : Split qs i j a b) (sel : SelectedGrid qs i j)
    (lab : Unequal qs a b) : vc qs j = 18 ∧ vr qs i = 18 := by
  have h : ¬(vc qs j = 19 ∨ vr qs i = 19) := by
    intro rep
    have := (repeated_split sel sp rep).2.1
    unfold Unequal at lab
    dsimp only at lab
    omega
  rcases sel.profile with h|h|h <;> omega

theorem same_bound (sel : SelectedGrid qs i j) (z : Nat) :
    (cellGroup qs (z%2) (z%2)).length ≤ 10 := by
  rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with hz|hz
  · rw [hz,sel.equalEven]; decide
  · rw [hz,sel.equalOdd]; decide

theorem Split.refine (sp : Split qs i j a b) (sel : SelectedGrid qs i j)
    (lab : Unequal qs a b) : ReducedUnequal qs i j a b := by
  obtain ⟨cm,rn⟩ := sp.smaller sel lab
  have ij := sel.opposite
  have ha := sp.ax
  have hb := sp.by'
  have ha' : (a+1)%2 = j := by omega
  have hb' : (b+1)%2 = i := by omega
  have gi := same_bound sel a
  have gj := same_bound sel b
  rw [ha] at gi
  rw [hb] at gj
  have f := four_bounds ha hb (k:=1) (by omega) (colour_sizes sel).2
    (by rw [sel.matching]; decide) sel.covered
  have o := four_bounds ha' hb' (k:=1) (by omega) (colour_sizes sel).2
    (Nat.le_of_eq sel.complementary) sel.otherCovered
  have c := four_bounds ha hb' (k:=0) (by omega) (colour_sizes sel).1 gi sel.sameColumns
  have r := four_bounds ha' hb (k:=0) (by omega) (colour_sizes sel).1 gj sel.sameRows
  have m : (piece (cols qs j) (a+1)).length + (piece (cols qs j) (a+1+2)).length = 18 :=
    (piece_total ha' (lines_parity _ _)).trans cm
  have n : (piece (rows qs i) (b+1)).length + (piece (rows qs i) (b+1+2)).length = 18 :=
    (piece_total hb' (lines_parity _ _)).trans rn
  have x : (piece (cols qs i) a).length + (piece (cols qs i) (a+2)).length = 19 :=
    (piece_total ha (lines_parity _ _)).trans sel.columns
  have y : (piece (rows qs j) b).length + (piece (rows qs j) (b+2)).length = 19 :=
    (piece_total hb (lines_parity _ _)).trans sel.rows
  have bo := o.box (by omega) (by omega)
  have bc := c.box (by omega) (by omega)
  have br := r.box (by omega) (by omega)
  have flip {x y z : Nat} (h : x+y=z) : y=z-x := by omega
  obtain ⟨od,os,_⟩ := other_labels (colour qs 1) a b
  obtain ⟨rd,rs⟩ := crossed_labels (colour qs 0) a b
  rw [od,os,flip f.sums,flip m,flip n] at bo
  rw [flip x,flip n] at bc
  rw [rd,rs,flip c.differences,flip m,flip y,← sp.equal] at br
  have := c.differences
  have := c.sums
  have := sp.sizes
  exact simultaneous (by omega) lab (by omega) (by omega) (by omega) (by omega) bo bc br

/-- This replaces the order-six elimination in Part IV.2. -/
theorem Split.ten_nine (sp : Split qs i j a b) (sel : SelectedGrid qs i j) :
    (piece (cols qs i) a).length = 10 ∧ (piece (rows qs j) b).length = 10 ∧
    (piece (cols qs i) (a+2)).length = 9 ∧ (piece (rows qs j) (b+2)).length = 9 := by
  have h := sp.counts
  have := sp.equal
  have := sp.equalMinor
  have := sp.sizes
  rcases h with ⟨t,_⟩|⟨_,lab⟩
  · omega
  have := (sp.refine sel lab).1
  omega

end Queen75.Four
