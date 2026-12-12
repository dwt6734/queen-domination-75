import Queen75.Eq19

/-! # Simultaneous residue splits for the two colours -/

namespace Queen75.Eq19

open Spacing Four Large ZI

variable {qs : List Cell} {i a b : Nat}

def tint (qs : List Cell) (i : Nat) := colour qs ((i+1)%2)

structure Major (ts : List Nat) (i a : Nat) : Prop where
  ax : a%2 = i
  small : a < 4
  order : (piece (linesOf ts i) (a+2)).length ≤ (piece (linesOf ts i) a).length

theorem major (ts : List Nat) (i : Nat) (hi : i ≤ 1) : ∃ a, Major ts i a := by
  obtain ⟨a,ha,sa,oa⟩ := order_pieces ts i hi
  exact ⟨a,ha,sa,oa⟩

structure Pair (qs : List Cell) (i a b : Nat) : Prop where
  hx : Major (qs.map Prod.fst) i a
  hy : Major (qs.map Prod.snd) 1 b
  x : (R qs i a).length = 10
  y : (U qs 1 b).length = 10
  u : (X qs i a).length = 9
  v : (Y qs 1 b).length = 9
  labels :
    ((diffs (tint qs i) a b).length = 9 ∧ (sums (tint qs i) a b).length = 9) ∨
    ((diffs (tint qs i) a (b+2)).length = 9 ∧ (sums (tint qs i) a (b+2)).length = 9)

private theorem labels {x y t r d s u v : Nat}
    (f : FourBounds x y t r d s u v) (hx : x+t = 19) (hy : y+r = 19)
    (ox : t ≤ x) (oy : r ≤ y) (e : (d+s)%2 = 0)
    (av : 16 ≤ d+v ∧ 16 ≤ u+s)
    (no : ¬((d = 8 ∧ v = 9) ∨ (d = 9 ∧ v = 8)) ∧
          ¬((u = 8 ∧ s = 9) ∨ (u = 9 ∧ s = 8))) :
    x=10 ∧ y=10 ∧ t=9 ∧ r=9 ∧ ((d=9 ∧ s=9) ∨ (u=9 ∧ v=9)) := by
  have ok := f.allowed hx hy ox oy e av.1 av.2
  have eq := (f.ordered hx hy ox oy).1
  have := f.differences
  have := f.sums
  unfold Allowed at ok
  omega

theorem Board.pair (h : Board qs) (mx : Major (qs.map Prod.fst) i a)
    (my : Major (qs.map Prod.snd) 1 b) : Pair qs i a b := by
  have ha := mx.ax
  have hb := my.ax
  have hi : i ≤ 1 := by omega
  have len := h.size ((i+1)%2) (by omega)
  have gr := h.group i 1 hi (by decide)
  have f := four_bounds ha hb rfl len (by omega) (h.grid i 1)
  have hx : (piece (cols qs i) a).length + (piece (cols qs i) (a+2)).length = 19 :=
    (piece_total ha (lines_parity (qs.map Prod.fst) i)).trans (h.x _ hi)
  have hy : (piece (rows qs 1) b).length + (piece (rows qs 1) (b+2)).length = 19 :=
    (piece_total hb (lines_parity (qs.map Prod.snd) 1)).trans (h.y 1 (by decide))
  have e : ((diffs (colour qs ((i+1)%2)) a b).length +
      (sums (colour qs ((i+1)%2)) a b).length)%2 = 0 := by
    have p : ∀ q ∈ colour qs ((i+1)%2), (q.1+q.2)%2 = (a+b)%2 := by
      intro q hq
      have : (q.1+q.2)%2 = (i+1)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
      omega
    have m := supply a b p
    rw [ha,hb,colour_group] at m
    omega
  have ha' : (a+1)%2 = 1-i := by omega
  have hb' : (b+1)%2 = 0 := by omega
  have eq : (1-i+0)%2 = (i+1)%2 := by omega
  have gr' := h.group (1-i) 0 (by omega) (by decide)
  have cv := h.grid (1-i) 0
  rw [eq] at cv
  have g := four_bounds ha' hb' eq len (by omega) cv
  have xx : (piece (cols qs (1-i)) (a+1)).length +
      (piece (cols qs (1-i)) (a+1+2)).length = 19 :=
    (piece_total ha' (lines_parity (qs.map Prod.fst) (1-i))).trans (h.x _ (by omega))
  have yy : (piece (rows qs 0) (b+1)).length +
      (piece (rows qs 0) (b+1+2)).length = 19 :=
    (piece_total hb' (lines_parity (qs.map Prod.snd) 0)).trans (h.y 0 (by decide))
  have av := g.average (by omega) (by omega)
  have no := g.no_adjacent (by omega) (by omega) (by omega)
  obtain ⟨dd,ss,dd',ss'⟩ := other_labels (colour qs ((i+1)%2)) a b
  rw [dd,ss,dd',ss'] at av no
  -- ordered labels now fix all four cardinalities
  have q := labels f hx hy mx.order my.order e av no
  obtain ⟨nx,ny,nu,nv,L⟩ := q
  exact ⟨mx,my,by simp [R,axis,nx],by simp [U,axis,ny],by simp [X,R,axis,nu],
    by simp [Y,U,axis,nv],L⟩

end Queen75.Eq19
