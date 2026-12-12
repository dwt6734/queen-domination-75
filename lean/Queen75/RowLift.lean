import Queen75.BoardReflection
import Queen75.FullMoments

/-!
# Reflecting the rows in grids with at least 39 columns

The two large rectangles share twenty rows, so they have the same row
reflection. A fixed row under that reflection would require at least
39 distinct difference labels. Thus the enlarged row list has even length.
The perimeter bound leaves exactly 38 rows after reflection.
-/
namespace Queen75.Full
open Queen75.Imbalance
variable {qs : List Cell}

private theorem row_partition (qs : List Cell) (j : Nat) :
    (BoardReflection.groupAt qs 0 j ++ BoardReflection.groupAt qs 1 j).Perm qs := by
  let p := fun q => squareSum q%2 == (0+j)%2
  have eq : (fun q => !p q) = (fun q => squareSum q%2 == (1+j)%2) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [p,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    omega
  have h := List.filter_append_perm p qs
  rw [eq] at h
  exact h

private theorem row_class {xs ys : List Nat} {gs : List Cell} {b : Int}
    (axis : BoardReflection.Axis ys xs (gs.map Prod.swap) b) :
    ((diff gs).map (fun z => 2*b-z)).Perm (plus gs) := by
  have h := (axis.labels 0).map (fun z => z+b)
  have left : (BoardReflection.diff (gs.map Prod.swap) b 0).map (fun z => z+b) =
      (diff gs).map (fun z => 2*b-z) := by
    simp only [BoardReflection.diff,Spacing.D,diff,List.map_map,Function.comp_def,
      Spacing.move,Spacing.shift,Prod.fst_swap,Prod.snd_swap]
    exact List.map_congr_left (by intro q _; omega)
  have right : (BoardReflection.plus (gs.map Prod.swap) b 0).map (fun z => z+b) =
      plus gs := by
    simp only [BoardReflection.plus,Spacing.S,plus,List.map_map,Function.comp_def,
      Spacing.move,Spacing.shift,Prod.fst_swap,Prod.snd_swap]
    exact List.map_congr_left (by intro q _; omega)
  rwa [left,right] at h

private theorem row_identity (qs : List Cell) (b : Int) :
    (plus qs).sum - ((diff qs).map (fun z => 2*b-z)).sum =
      2*((qY qs).sum - (qs.length:Int)*b) := by
  induction qs with
  | nil => simp [plus,diff,qY,axis]
  | cons q qs ih =>
    simp only [plus,diff,qY,axis,List.map_cons,List.sum_cons,List.length_cons,
      Int.ofNat_succ,Int.add_mul,Int.one_mul] at ih ⊢
    omega

private theorem row_labels (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (hk : qs.length=38) (x0 : 19 ≤ vc qs 0) (x1 : 19 ≤ vc qs 1)
    (j : Nat) (hj : vr qs j=20) :
    ∃ b : Int, (qY qs).sum = 38*b ∧ ((diff qs).map (fun z => 2*b-z)).Perm (plus qs) := by
  obtain ⟨b,hb,_⟩ := BoardReflection.board_rows dom bal (i:=0) (by omega) hj
  obtain ⟨c,hc,_⟩ := BoardReflection.board_rows dom bal (i:=1) (by omega) hj
  have := hb.lineMean
  have := hc.lineMean
  have e : c = b := by omega
  subst c
  have part := row_partition qs j
  have fst := (part.symm.map (fun q => (q.2:Int)-q.1)).map (fun z => 2*b-z)
  have snd := part.map (fun q => (q.2:Int)+q.1-74)
  rw [List.map_append,List.map_append] at fst
  rw [List.map_append] at snd
  have p : ((diff qs).map (fun z => 2*b-z)).Perm (plus qs) :=
    (fst.trans ((row_class hb).append (row_class hc))).trans snd
  have l := row_identity qs b
  rw [Even.perm_sum p,hk] at l
  exact ⟨b,by omega,p⟩

/-- Reflection about a common row mean preserves coverage across both
colours. The column count excludes fixed points even without splitting
the columns into parity classes. -/
private theorem extend_rows (dom : Dominates 75 qs) (hk : qs.length=38)
    (lx : 39 ≤ (cols qs).length) (ly : 37 ≤ (rows qs).length) {b : Int}
    (p : ((diff qs).map (fun z => 2*b-z)).Perm (plus qs)) :
    ∃ ys : List Int, rows qs ⊆ ys ∧ ys.Nodup ∧ ys.length=38 ∧
      (∀ y ∈ ys, 2*b-y ∈ ys) ∧ ZI.Cover (cols qs) ys (diff qs) (plus qs) := by
  let zs := mirror ((rows qs).map (·-b))
  let ys := zs.map (·+b)
  have nz : zs.Nodup := nd_distinct _
  have sy : Symmetric zs := mirror_symm _
  have ny : ys.Nodup := by
    rw [show ys = zs.map (·+b) from rfl,List.Nodup,List.pairwise_map]
    exact nz.imp (by intro x y ne e; apply ne; omega)
  have sub : rows qs ⊆ ys := by
    intro y hy
    have hm : y-b ∈ zs := mem_mirror.mpr (.inl (List.mem_map_of_mem hy))
    exact List.mem_map.mpr ⟨y-b,hm,by omega⟩
  have sym : ∀ y ∈ ys, 2*b-y ∈ ys := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨-z,sy _ hz,by omega⟩
  have reverse (s : Int) (hs : s ∈ plus qs) : 2*b-s ∈ diff qs := by
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (p.symm.subset hs)
    rwa [show 2*b-s = z by omega]
  have cov : ZI.Cover (cols qs) ys (diff qs) (plus qs) := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rcases mem_mirror.mp hz with hm|hm
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hm
      rw [show z+b = u by omega]
      exact on_grid dom _ hx _ hu
    · obtain ⟨u,hu,e⟩ := List.mem_map.mp hm
      rcases on_grid dom x hx u hu with hd|hs
      · right
        exact p.subset (List.mem_map.mpr ⟨_,hd,by omega⟩)
      · left
        rw [show z+b-x = 2*b-(u+x) by omega]
        exact reverse _ hs
  have dl : (diff qs).length = 38 := by simp [diff,hk]
  have sl : (plus qs).length = 38 := by simp [plus,hk]
  have noZero : 0 ∉ zs := by
    intro hz
    have center : b ∈ ys := List.mem_map.mpr ⟨0,hz,by omega⟩
    have nd : ((cols qs).map (fun x => b-x)).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (cols_nd qs).imp (by intro x y ne e; apply ne; omega)
    have into : (cols qs).map (fun x => b-x) ⊆ diff qs := by
      intro z h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      rcases cov _ hx _ center with hd|hs
      · exact hd
      · rw [show b-x = 2*b-(b+x) by omega]
        exact reverse _ hs
    have e := Even.size nd into
    rw [List.length_map,dl] at e
    omega
  have lo := Even.size (rows_nd qs) sub
  have hi := Spacing.two_directions (cols_nd qs) ny (by omega) (by omega) cov
  have even := symmetric_even nz sy noZero
  have eq : ys.length=zs.length := List.length_map _
  exact ⟨ys,sub,ny,by omega,sym,cov⟩

/-- The two column classes have size at least 19, as forced by
their upper bound of twenty and their combined size. -/
theorem row_lift_wide {qs : List Cell} (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (hk : qs.length=38) (x : 39 ≤ (cols qs).length)
    (y : 37 ≤ (rows qs).length) (j : Nat) (hj : vr qs j=20) :
    ∃ b : Int, (qY qs).sum=38*b ∧ ((diff qs).map (fun z=>2*b-z)).Perm (plus qs) ∧
      ∃ ys : List Int, rows qs ⊆ ys ∧ ys.Nodup ∧ ys.length=38 ∧
        (∀ y ∈ ys, 2*b-y ∈ ys) ∧ ZI.Cover (cols qs) ys (diff qs) (plus qs) := by
  have len : vc qs 0 + vc qs 1 = (cols qs).length := by
    rw [cols,axis,List.length_map]
    exact parity_lengths _ _
  have hx : 19 ≤ vc qs 0 ∧ 19 ≤ vc qs 1 := by
    obtain ⟨_,_,_,u,_,v,_⟩ := bal
    omega
  obtain ⟨b,avg,p⟩ := row_labels dom bal hk hx.1 hx.2 j hj
  exact ⟨b,avg,p,extend_rows dom hk x y p⟩

theorem row_lift {qs : List Cell} (_ok : Legal 75 qs)
    (dom : Dominates 75 qs) (bal : Balanced19 qs) (hk : qs.length=38)
    (x0 : vc qs 0=20) (x1 : vc qs 1=20)
    (y : (rows qs).length=37) (j : Nat) (hj : vr qs j=20) :
    ∃ b : Int, (qY qs).sum=38*b ∧ ((diff qs).map (fun z=>2*b-z)).Perm (plus qs) ∧
      ∃ ys : List Int, rows qs ⊆ ys ∧ ys.Nodup ∧ ys.length=38 ∧
        (∀ y ∈ ys, 2*b-y ∈ ys) ∧ ZI.Cover (cols qs) ys (diff qs) (plus qs) := by
  have lx : (cols qs).length=40 := by
    rw [cols,axis,List.length_map,← parity_lengths id]
    change vc qs 0 + vc qs 1 = 40
    omega
  exact row_lift_wide dom bal hk (by omega) (by omega) j hj

end Queen75.Full
