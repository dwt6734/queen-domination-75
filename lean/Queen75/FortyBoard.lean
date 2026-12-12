import Queen75.FortyOdd
import Queen75.FullAccounting
import Queen75.FortySplit

/-!
# Forty translated columns and thirty-seven unshifted rows

Each colour uses a common list for both signs. Interchanging the
parity classes of rows also interchanges the diagonal lists.
-/
namespace Queen75.Forty
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
open Queen75.Even (sq)

structure Grid (Z W R T H J : List Int) : Prop where
  lz : Z.length = 20
  lw : W.length = 20
  lr : R.length = 19
  lt : T.length = 18
  lh : H.length = 19
  lj : J.length = 19
  nz : Z.Nodup
  nw : W.Nodup
  nr : R.Nodup
  nt : T.Nodup
  nh : H.Nodup
  nj : J.Nodup
  sz : Symmetric Z
  sw : Symmetric W
  zz0 : 0 ∉ Z
  ww0 : 0 ∉ W
  pz : ∀ z ∈ Z, z%2 = 0
  pw : ∀ w ∈ W, w%2 = 1
  pr : ∀ r ∈ R, r%2 = 1
  pt : ∀ t ∈ T, t%2 = 0
  ph : ∀ h ∈ H, h%2 = 1
  pj : ∀ u ∈ J, u%2 = 0
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  bw : ∀ w ∈ W, -37 ≤ w ∧ w ≤ 37
  br : ∀ r ∈ R, -37 ≤ r ∧ r ≤ 37
  bt : ∀ t ∈ T, -37 ≤ t ∧ t ≤ 37
  bh : ∀ h ∈ H, -75 ≤ h ∧ h ≤ 75
  bj : ∀ u ∈ J, -75 ≤ u ∧ u ≤ 75
  zr : Cover Z R H H
  wr : Cover W R J J
  zt : Cover Z T J J
  wt : Cover W T H H
  sumZ : Z.sum = 0
  sumW : W.sum = 0
  total : R.sum + T.sum + H.sum + J.sum = 0
  lower : 70300 ≤ sq Z + sq W + sq R + sq T + sq H + sq J

theorem Grid.bz36 {Z W R T H J : List Int} (g : Grid Z W R T H J) :
    ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36 := by
  intro x hx
  have := g.pz x hx
  have := g.bz x hx
  omega

theorem Grid.translated {Z W R T H J : List Int} (g : Grid Z W R T H J) (q : Int) :
    70300 + 75*(q*q) ≤ sq Z + sq W + sq (R.map (·-q)) + sq (T.map (·-q)) +
      sq (H.map (·-q)) + sq (J.map (·-q)) := by
  have shift (xs : List Int) :
      sq (xs.map (·-q)) = sq xs - 2*(q*xs.sum) + (xs.length:Int)*(q*q) := by
    have := (Full.sq_translation xs (-q)).2
    simp only [Int.sub_eq_add_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg] at this ⊢
    exact this
  rw [shift,shift,shift,shift,g.lr,g.lt,g.lh,g.lj]
  have e := congrArg (q * ·) g.total
  simp only [Int.mul_add,Int.mul_zero] at e
  have := g.lower
  omega

private theorem parity_parts {α : Type} (f : α → Nat) (xs : List α)
    (i k : Nat) (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k) :
    (byParity f xs i ++ byParity f xs k).Perm xs := by
  have e : (fun q => !(f q%2 == i)) = (fun q => f q%2 == k) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    omega
  have p := List.filter_append_perm (fun q => f q%2 == i) xs
  rw [e] at p
  exact p

private theorem row_total (gs : List Cell) (a : Int) :
    (diff gs a 0).sum + (plus gs a 0).sum = 2*(Full.qY gs).sum := by
  induction gs with
  | nil => simp [diff,plus,Spacing.D,Spacing.S,Full.qY,Full.axis]
  | cons g gs ih =>
    simp only [diff,plus,Spacing.D,Spacing.S,Full.qY,Full.axis,Spacing.move,Spacing.shift,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem sum_join (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

variable {qs : List Cell} {i k j : Nat} {a b : Int}

private theorem group_parts (qs : List Cell) (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k) :
    (groupAt qs i 0 ++ groupAt qs k 0).Perm qs :=
  parity_parts squareSum qs ((i+0)%2) ((k+0)%2) (by omega) (by omega) (by omega)

private theorem total_identity (h : Pair qs 0 a a) (ok : Legal 75 qs)
    (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k)
    (z : Axis (columns qs i) (rows qs 0) (groupAt qs i 0) a)
    (w : Axis (columns qs k) (rows qs 0) (groupAt qs k 0) a) :
    (coords (rows qs 0) 0).sum + (coords (rows qs 1) 0).sum +
      (diff (groupAt qs i 0) a 0).sum + (diff (groupAt qs k 0) a 0).sum = 0 := by
  have rs : (coords (rows qs 0) 0).sum + (coords (rows qs 1) 0).sum = (Full.rows qs).sum := by
    rw [← sum_join]
    have p := (parity_parts id (vacant 75 (qs.map Prod.snd)) 0 1
      (by decide) (by decide) (by decide)).map (Spacing.shift (37+0))
    rw [List.map_append] at p
    exact Even.perm_sum p
  have ys : (Full.qY (groupAt qs i 0)).sum + (Full.qY (groupAt qs k 0)).sum =
      (Full.qY qs).sum := by
    rw [← sum_join]
    have p := ((group_parts qs hi hk ne).map Prod.snd).map (Spacing.shift (37+0))
    rw [List.map_append,List.map_append] at p
    exact Even.perm_sum p
  have := (h.row_sums ok).1
  have := row_total (groupAt qs i 0) a
  have := row_total (groupAt qs k 0) a
  have := Even.perm_sum (z.labels 0)
  have := Even.perm_sum (w.labels 0)
  omega

private theorem other_cover (dom : Dominates 75 qs) (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k)
    (w : Axis (columns qs k) (rows qs 0) (groupAt qs k 0) a) :
    Cover (coords (columns qs i) a) (coords (rows qs 1) 0)
      (diff (groupAt qs k 0) a 0) (diff (groupAt qs k 0) a 0) := by
  have c : Cover (coords (columns qs i) a) (coords (rows qs 1) 0)
      (diff (groupAt qs i 1) a 0) (plus (groupAt qs i 1) a 0) :=
    translate_grid (subgrid_colour (vacancy_grid dom) i 1) _ _
  have e : groupAt qs i 1 = groupAt qs k 0 := by
    unfold groupAt
    rw [show (i+1)%2=(k+0)%2 by omega]
  rw [e] at c
  exact fun x hx y hy => (c x hx y hy).imp id (fun h => (w.labels 0).symm.subset h)

private theorem column_bound (z : Axis (columns qs i) (rows qs 0) (groupAt qs i 0) a) :
    ∀ x ∈ coords (columns qs i) a, -37 ≤ x ∧ x ≤ 37 := by
  intro x hx
  have := shifted_range hx
  have := shifted_range (z.sym _ hx)
  omega

private theorem label_range (ok : Legal 75 qs) (lo : -1 ≤ a) (hi : a ≤ 1)
    {l : Int} (hl : l ∈ diff (groupAt qs i 0) a 0) :
    -75 ≤ l ∧ l ≤ 75 ∧ (l-a)%2 = (i:Int)%2 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have hp : (q.1+q.2)%2=(i+0)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  obtain ⟨qx,qy⟩ := ok.2 q (List.mem_filter.mp hq).1
  simp only [Spacing.move,Spacing.shift] at e
  omega

private theorem colour_energy {gs : List Cell}
    (p : (diff gs a 0).Perm (plus gs a 0)) :
    sq (diff gs a 0) =
      sq (coords (gs.map Prod.fst) a) + sq (coords (gs.map Prod.snd) 0) := by
  let ps := (gs.map (Spacing.move (37+a) (37+0))).map Prod.swap
  have d : Even.D ps = diff gs a 0 := by
    simp only [ps,Even.D,diff,Spacing.D,List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
  have s : Even.S ps = plus gs a 0 := by
    simp only [ps,Even.S,plus,Spacing.S,List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
  have y : Even.X ps = coords (gs.map Prod.snd) 0 := by
    simp only [ps,Even.X,coords,List.map_map,Function.comp_def,Spacing.move,Prod.fst_swap]
  have x : Even.Y ps = coords (gs.map Prod.fst) a := by
    simp only [ps,Even.Y,coords,List.map_map,Function.comp_def,Spacing.move,Prod.snd_swap]
  have e := (Even.energy ps).2.2
  have eq : sq (diff gs a 0) = sq (plus gs a 0) := Even.perm_sum (p.map _)
  rw [d,s,x,y] at e
  omega

private theorem coord_split {xs ys zs : List Nat} (p : (xs ++ ys).Perm zs) (a : Int) :
    sq (coords xs a) + sq (coords ys a) = sq (coords zs a) := by
  apply (Full.perm_moments _).2
  unfold coords
  rw [← List.map_append]
  exact p.map _

private theorem shift_energy (xs : List Nat) (a : Int) :
    sq (coords xs a) = sq (Full.axis xs) + 2*(-a*(Full.axis xs).sum) +
      (xs.length:Int)*((-a)*(-a)) := by
  have eq : coords xs a = (Full.axis xs).map (·+ -a) := by
    simp only [coords,Full.axis,Spacing.shift,List.map_map,Function.comp_def]
    exact List.map_congr_left (by intro q _; unfold Spacing.shift; omega)
  rw [eq,(Full.sq_translation _ _).2,Full.axis,List.length_map]

private theorem shifted_bound {ts : List Nat} (ht : ∀ x ∈ ts, x < 75)
    (lt : ts.length=38) (lv : (vacant 75 ts).length=40) (a : Int) :
    35150 ≤ sq (coords ts a) + sq (coords (vacant 75 ts) a) := by
  obtain ⟨r,_,_,len,sum,energy⟩ := Full.accounting ht
  have lr : r.length=3 := by omega
  have s := (Full.sq_translation r (-a)).2
  rw [lr,← sum] at s
  have nn (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  have nonneg (xs : List Int) : 0 ≤ sq xs := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih => exact Int.add_nonneg (nn x) ih
  have := nonneg (r.map (·+ -a))
  have := nn a
  rw [shift_energy,shift_energy,lt,lv]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_add] at s ⊢
  omega

private theorem energy_bound (h : Pair qs 0 a a) (ok : Legal 75 qs)
    (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k)
    (z : Axis (columns qs i) (rows qs 0) (groupAt qs i 0) a)
    (w : Axis (columns qs k) (rows qs 0) (groupAt qs k 0) a) :
    70300 ≤ sq (coords (columns qs i) a) + sq (coords (columns qs k) a) +
      sq (coords (rows qs 0) 0) + sq (coords (rows qs 1) 0) +
      sq (diff (groupAt qs i 0) a 0) + sq (diff (groupAt qs k 0) a 0) := by
  have lv := h.nx
  rw [Full.cols,Full.axis,List.length_map] at lv
  have x := shifted_bound (ts:=qs.map Prod.fst) (by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    exact (ok.2 q hq).1) (by rw [List.length_map,h.len]) lv a
  have y : sq (coords (qs.map Prod.snd) 0) +
      sq (coords (vacant 75 (qs.map Prod.snd)) 0) = 35150 := (h.row_sums ok).2
  have xsplit : (columns qs i ++ columns qs k).Perm (vacant 75 (qs.map Prod.fst)) :=
    parity_parts id _ i k hi hk ne
  have ysplit : (rows qs 0 ++ rows qs 1).Perm (vacant 75 (qs.map Prod.snd)) :=
    parity_parts id _ 0 1 (by decide) (by decide) (by decide)
  have qsplit (f : Cell → Nat) :
      ((groupAt qs i 0).map f ++ (groupAt qs k 0).map f).Perm (qs.map f) := by
    rw [← List.map_append]
    exact (group_parts qs hi hk ne).map _
  rw [← coord_split xsplit,← coord_split (qsplit Prod.fst)] at x
  rw [← coord_split ysplit,← coord_split (qsplit Prod.snd)] at y
  rw [colour_energy (z.labels 0),colour_energy (w.labels 0)]
  omega

private theorem normalized (h : Pair qs 0 a a) (ok : Legal 75 qs)
    (hi : i ≤ 1) (hk : k ≤ 1) (ne : i ≠ k) (pi : (37+a)%2=i)
    (z : Axis (columns qs i) (rows qs 0) (groupAt qs i 0) a)
    (w : Axis (columns qs k) (rows qs 0) (groupAt qs k 0) a) :
    Grid (coords (columns qs i) a) (coords (columns qs k) a)
      (coords (rows qs 0) 0) (coords (rows qs 1) 0)
      (diff (groupAt qs i 0) a 0) (diff (groupAt qs k 0) a 0) := by
  have b := h.limit ok
  have lo : -1 ≤ a := by omega
  have up : a ≤ 1 := by omega
  refine ⟨z.size,w.size,?_,?_,?_,?_,z.nd,w.nd,shifted_nd _ _ _,shifted_nd _ _ _,
    z.ndD 0,w.ndD 0,z.sym,w.sym,z.nz,w.nz,?_,?_,?_,?_,?_,?_,column_bound z,column_bound w,
    ?_,?_,?_,?_,z.cover 0,w.cover 0,other_cover h.dom hi hk ne w,other_cover h.dom hk hi ne.symm z,
    z.sum,w.sum,total_identity h ok hi hk ne z w,energy_bound h ok hi hk ne z w⟩
  · rw [coords,List.length_map]
    exact h.row
  · rw [coords,List.length_map]
    exact h.other
  · simp only [diff,Spacing.D,List.length_map,z.num]
  · simp only [diff,Spacing.D,List.length_map,w.num]
  · intro x hx; have := shifted_range hx; omega
  · intro x hx; have := shifted_range hx; omega
  · intro x hx; have := shifted_range hx; omega
  · intro x hx; have := shifted_range hx; omega
  · intro l hl; have := label_range ok lo up hl; omega
  · intro l hl; have := label_range ok lo up hl; omega
  · intro x hx; have := shifted_range hx; omega
  · intro x hx; have := shifted_range hx; omega
  · intro l hl; have := label_range ok lo up hl; omega
  · intro l hl; have := label_range ok lo up hl; omega

/-- Centre both column classes using the integral mean, then order
them by parity in the translated frame. -/
theorem Pair.grid (h : Pair qs j a b) (ok : Legal 75 qs) : ∃ Z W R T H J, Grid Z W R T H J := by
  have eq := h.integral ok
  subst b
  have j0 : j=0 := by have := h.parity ok; omega
  subst j
  by_cases e : (37+a)%2=0
  · exact ⟨_,_,_,_,_,_,normalized h ok (i:=0) (k:=1)
      (by decide) (by decide) (by decide) e h.left h.right⟩
  · exact ⟨_,_,_,_,_,_,normalized h ok (i:=1) (k:=0)
      (by decide) (by decide) (by decide) (by omega) h.right h.left⟩

theorem Grid.split {Z W R T H J : List Int} (g : Grid Z W R T H J) :
    ∃ z r : Int, Split Z R H z r :=
  split_four g.nz g.nw g.nr g.nh g.lz g.lw g.lr g.lh g.lj g.sz g.sw g.pz g.pw
    g.pr g.ph g.pj g.bz36 g.zr g.wr

end Queen75.Forty
