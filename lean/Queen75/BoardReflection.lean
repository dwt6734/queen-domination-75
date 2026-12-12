import Queen75.Exceptional
import Queen75.Square

/-!
# Reflecting vacant parity classes on the original board

The mean parameters a and b use centred board coordinates. The
corresponding unshifted means are 37+a and 37+b. A rectangle with
20 columns and at least 19 rows supplies an integral column mean
because the 20 columns and the 19 queens have the same mean. This
argument does not require a parity assumption on the coordinates.
-/
namespace Queen75.BoardReflection
open Queen75.Spacing Queen75.Imbalance Queen75.ZI

def coords (ts : List Nat) (a : Int) := ts.map (shift (37+a))
def diff (gs : List Cell) (a b : Int) := D (gs.map (move (37+a) (37+b)))
def plus (gs : List Cell) (a b : Int) := S (gs.map (move (37+a) (37+b)))

/-- The row shift is free, since centring the columns alone makes
the two diagonal lists equal. -/
structure Axis (xs ys : List Nat) (gs : List Cell) (a : Int) : Prop where
  lineMean : Interp.Xs xs = 20*(37+a)
  queenMean : Interp.U gs = 19*(37+a)
  sum : (coords xs a).sum = 0
  sym : Symmetric (coords xs a)
  nd : (coords xs a).Nodup
  nz : 0 ∉ coords xs a
  size : (coords xs a).length = 20
  other : 19 ≤ ys.length ∧ ys.length ≤ 20
  num : gs.length = 19
  labels : ∀ b, (diff gs a b).Perm (plus gs a b)
  ndD : ∀ b, (diff gs a b).Nodup
  ndS : ∀ b, (plus gs a b).Nodup
  cover : ∀ b, Cover (coords xs a) (coords ys b) (diff gs a b) (diff gs a b)

/-- Two integral centres, identical axes after centring and a common
symmetric diagonal list. -/
structure Both (xs ys : List Nat) (gs : List Cell) (a b : Int) : Prop where
  cols : Axis xs ys gs a
  rows : Axis ys xs (gs.map Prod.swap) b
  rowMean : Interp.V gs = 19*(37+b)
  axes : (coords xs a).Perm (coords ys b)
  translate : ((coords xs 0).map (fun z => z+(b-a))).Perm (coords ys 0)
  symD : Symmetric (diff gs a b)
  symS : Symmetric (plus gs a b)
  zeroD : 0 ∈ diff gs a b
  zeroS : 0 ∈ plus gs a b

def columns (qs : List Cell) (i : Nat) := linesOf (qs.map Prod.fst) i
def rows (qs : List Cell) (j : Nat) := linesOf (qs.map Prod.snd) j
def groupAt (qs : List Cell) (i j : Nat) := colour qs ((i+j)%2)

private theorem shifted_sum (xs : List Nat) (a : Int) :
    (coords xs a).sum = Interp.Xs xs - (xs.length:Int)*(37+a) := by
  induction xs with
  | nil => simp [coords,Interp.Xs]
  | cons x xs ih =>
    simp only [coords,Interp.Xs,List.map_cons,List.sum_cons,List.length_cons,
      Int.ofNat_succ,Int.add_mul,Int.one_mul,shift] at ih ⊢
    omega

private theorem coords_nd {xs : List Nat} (n : xs.Nodup) (a : Int) :
    (coords xs a).Nodup := by
  rw [coords,List.Nodup,List.pairwise_map]
  exact n.imp (by intro x y h; unfold shift; omega)

private theorem translated {xs ys : List Nat} {gs : List Cell} (g : GridCovered xs ys gs)
    (a b : Int) : Cover (coords xs a) (coords ys b) (diff gs a b) (plus gs a b) :=
  translate_grid g _ _

/-- Both lists have the same support after centring. If either had
a repeat, at most 18 distinct labels each way would suffice. -/
private theorem common_labels {xs ys ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (c : Cover xs ys ds ss)
    (lx : xs.length = 20) (ly : 19 ≤ ys.length) (ld : ds.length = 19)
    (ls : ss.length = 19) (same : ∀ d : Int, d ∈ ds ↔ d ∈ ss) :
    ds.Perm ss ∧ ds.Nodup ∧ ss.Nodup ∧ Cover xs ys ds ds := by
  have cov : Cover xs ys ds ds := fun x hx y hy =>
    (c x hx y hy).imp id (same _).mpr
  have c' : Cover xs ys (distinct ds) (distinct ds) := fun x hx y hy =>
    (cov x hx y hy).imp mem_distinct.mpr mem_distinct.mpr
  have b := two_directions nx ny (by omega) (by omega) c'
  have nd := nd_min (l := ds) (by omega)
  obtain ⟨r,pr⟩ := Even.extraction ds ss nd (fun _ hx => (same _).mp hx)
  have lr := pr.length_eq
  rw [List.length_append] at lr
  rw [List.eq_nil_of_length_eq_zero (show r.length = 0 by omega),List.append_nil] at pr
  exact ⟨pr.symm,nd,pr.symm.nodup nd,cov⟩

/-- Integral mean and symmetry on the side of length 20. -/
theorem axis {xs ys : List Nat} {gs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (g : GridCovered xs ys gs)
    (lx : xs.length = 20) (ly : 19 ≤ ys.length) (lg : gs.length = 19) :
    ∃ a, Axis xs ys gs a := by
  have bound := grid_bound nx ny (by omega) (by omega) g
  have hm := Interp.mean_even nx ny g (by omega) (by omega) (by omega) (by omega)
  rw [lg,lx] at hm
  change 19 * Interp.Xs xs = 20 * Interp.U gs at hm
  let a := Interp.Xs xs - Interp.U gs - 37
  have xmean : Interp.Xs xs = 20*(37+a) := by unfold a; omega
  have qmean : Interp.U gs = 19*(37+a) := by unfold a; omega
  have ctr : (coords xs a).sum = 0 := by simp [shifted_sum,lx,xmean]
  have cx := coords_nd nx a
  have len : (coords xs a).length = 20 := by simp [coords,lx]
  have res (b : Int) : Symmetric (coords xs a) ∧ (diff gs a b).Perm (plus gs a b) ∧
      (diff gs a b).Nodup ∧ (plus gs a b).Nodup ∧
      Cover (coords xs a) (coords ys b) (diff gs a b) (diff gs a b) := by
    have cy := coords_nd ny b
    have l' : (coords ys b).length = ys.length := List.length_map _
    have d : (diff gs a b).length = 19 := by simp [diff,D,lg]
    have s : (plus gs a b).length = 19 := by simp [plus,S,lg]
    have c := translated g a b
    have refl := ZI.centred_reflect cx cy c (by omega) (by
      unfold Widths Width; omega) ctr
    exact ⟨refl.1,common_labels cx cy c len (by omega) d s refl.2⟩
  have sym := (res 0).1
  exact ⟨a,xmean,qmean,ctr,sym,cx,symmetric_no_zero cx sym (by rw [len]),
    len,⟨ly,by omega⟩,lg,fun b => (res b).2.1,fun b => (res b).2.2.1,
    fun b => (res b).2.2.2.1,fun b => (res b).2.2.2.2⟩

private theorem swapped_U (gs : List Cell) :
    Interp.U (gs.map Prod.swap) = Interp.V gs := by
  simp [Interp.U,Interp.V,Function.comp_def]

private theorem swapped_labels (gs : List Cell) (a b : Int) :
    diff (gs.map Prod.swap) b a = (diff gs a b).map Neg.neg ∧
    plus (gs.map Prod.swap) b a = plus gs a b := by
  simp only [diff,plus,D,S,List.map_map,Function.comp_def,move,Prod.fst_swap,Prod.snd_swap]
  constructor <;> apply List.map_congr_left <;> intro x hx <;> omega

private theorem original_translation {xs ys : List Nat} {a b : Int}
    (h : (coords xs a).Perm (coords ys b)) :
    ((coords xs 0).map (fun z => z+(b-a))).Perm (coords ys 0) := by
  have p := h.map (fun z => z+b)
  have e : (fun u : Nat => shift (37+a) u + b) =
      (fun u : Nat => shift (37+0) u + (b-a)) := by funext u; unfold shift; omega
  have f : (fun u : Nat => shift (37+b) u + b) = shift (37+0) := by
    funext u; unfold shift; omega
  simpa only [coords,List.map_map,Function.comp_def,e,f] using p

/-- On a square the two applications of reflection also make the common
label list symmetric. The geometric step then identifies the axes. -/
theorem both {xs ys : List Nat} {gs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (g : GridCovered xs ys gs)
    (lx : xs.length = 20) (ly : ys.length = 20) (lg : gs.length = 19) :
    ∃ a b, Both xs ys gs a b := by
  obtain ⟨a,x⟩ := axis nx ny g lx (by omega) lg
  obtain ⟨b,y⟩ := axis ny nx (Interp.swap_grid g) ly (by omega) (by simp [lg])
  have yr := y.labels a
  rw [(swapped_labels gs a b).1,(swapped_labels gs a b).2] at yr
  have neg : (diff gs a b).Perm ((diff gs a b).map Neg.neg) :=
    (x.labels b).trans yr.symm
  have sd : Symmetric (diff gs a b) :=
    fun z hz => neg.symm.subset (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have ss : Symmetric (plus gs a b) :=
    fun z hz => (x.labels b).subset (sd _ ((x.labels b).symm.subset hz))
  have ld : (diff gs a b).length = 19 := by simp [diff,D,lg]
  have zero : 0 ∈ diff gs a b := by
    by_cases z : 0 ∈ diff gs a b
    · exact z
    have bad := symmetric_even (x.ndD _) sd z
    omega
  have p := (centred_square x.nd y.nd (x.cover b)
    (by rw [x.size,ld]) (by rw [y.size,ld]) x.sym y.sym sd).1
  exact ⟨a,b,x,y,(swapped_U gs).symm.trans y.queenMean,p,original_translation p,
    sd,ss,zero,(x.labels b).subset zero⟩

/-- Twenty distinct lines of one parity have span at least 38,
so a centre of symmetry on this board is at distance at most 18
from its midpoint. -/
private theorem mean_bound {ts : List Nat} {i : Nat} {a : Int} {ys : List Nat}
    {gs : List Cell} (h : Axis (linesOf ts i) ys gs a) :
    -18 ≤ a ∧ a ≤ 18 := by
  by_cases hb : -18 ≤ a ∧ a ≤ 18
  · exact hb
  let p := ((i : Int)-(37+a))%2
  let small := (List.range 19).map (fun n : Nat => 2*(n : Int) - 18 + p)
  have sub : coords (linesOf ts i) a ⊆ small := by
    intro z hz
    have hp := shifted_range hz
    have hn := shifted_range (h.sym z hz)
    have he : z%2 = p := by unfold p; omega
    exact List.mem_map.mpr ⟨((z+18-p)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  have bad := size_subset h.nd sub
  rw [h.size,show small.length = 19 by simp [small]] at bad
  omega

private theorem group_size {qs : List Cell} (bal : Balanced19 qs) (i j : Nat) :
    (groupAt qs i j).length = 19 := by
  unfold groupAt colour
  rcases (show (i+j)%2 = 0 ∨ (i+j)%2 = 1 by omega) with h|h
  · rw [h]; exact bal.1
  · rw [h]; exact bal.2.1

private theorem grid {qs : List Cell} (dom : Dominates 75 qs) (i j : Nat) :
    GridCovered (columns qs i) (rows qs j) (groupAt qs i j) :=
  subgrid_colour (vacancy_grid dom) i j

/-- Column reflection on a parity rectangle of the balanced board. -/
theorem board_columns {qs : List Cell} {i j : Nat} (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hx : vc qs i = 20) (hy : 19 ≤ vr qs j) :
    ∃ a, Axis (columns qs i) (rows qs j) (groupAt qs i j) a ∧ -18 ≤ a ∧ a ≤ 18 := by
  obtain ⟨a,h⟩ := axis (line_nd _ _) (line_nd _ _) (grid dom i j) hx hy (group_size bal i j)
  exact ⟨a,h,mean_bound h⟩

/-- Row reflection on the transposed parity rectangle. -/
theorem board_rows {qs : List Cell} {i j : Nat} (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hx : 19 ≤ vc qs i) (hy : vr qs j = 20) :
    ∃ b, Axis (rows qs j) (columns qs i) ((groupAt qs i j).map Prod.swap) b ∧
      Interp.V (groupAt qs i j) = 19*(37+b) ∧ -18 ≤ b ∧ b ≤ 18 := by
  obtain ⟨b,h⟩ := axis (line_nd _ _) (line_nd _ _) (Interp.swap_grid (grid dom i j))
    hy hx (by rw [List.length_map,group_size bal])
  exact ⟨b,h,(swapped_U _).symm.trans h.queenMean,mean_bound h⟩

/-- Both reflections and the translation of the axes for a 20 by 20
vacant parity grid. -/
theorem board_square {qs : List Cell} {i j : Nat} (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hx : vc qs i = 20) (hy : vr qs j = 20) :
    ∃ a b, Both (columns qs i) (rows qs j) (groupAt qs i j) a b ∧
      -18 ≤ a ∧ a ≤ 18 ∧ -18 ≤ b ∧ b ≤ 18 := by
  obtain ⟨a,b,h⟩ := both (line_nd _ _) (line_nd _ _) (grid dom i j) hx hy (group_size bal i j)
  obtain ⟨lo,hi⟩ := mean_bound h.cols
  exact ⟨a,b,h,lo,hi,mean_bound h.rows⟩

end Queen75.BoardReflection
