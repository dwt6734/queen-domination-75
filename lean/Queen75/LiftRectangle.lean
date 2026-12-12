import Queen75.LiftSplit
import Queen75.FortyH

/-!
# Completing either parity rectangle in the 38 by 38 case

The completion depends only on the 20 by 19 grid, not on the
second class of columns. This module separates the square argument
from the accounting constraints of the 40 by 37 case and reuses the
same list of 528 triples.
-/
namespace Queen75.Lift
open Queen75.Imbalance Queen75.ZI Queen75.Radii

private structure Rectangle (Z R H : List Int) (h : Int) : Prop where
  nz : Z.Nodup
  nh : H.Nodup
  lz : Z.length=20
  lh : H.length=19
  sz : Symmetric Z
  zz0 : 0 ∉ Z
  pz : ∀ z ∈ Z, z%2=0
  ph : ∀ a ∈ H, a%2=0
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  lifted : Z.Perm (h :: R)
  zr : Cover Z R H H
  hh : h ∈ Z

variable {Z R H : List Int} {h : Int}

private theorem sub_nd {xs : List Int} (nx : xs.Nodup) (q : Int) :
    (xs.map (·-q)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact nx.imp (by intros; omega)

private theorem sub_cover {xs ys ls : List Int} (cov : Cover xs ys ls ls) (q : Int) :
    Cover xs (ys.map (·-q)) (ls.map (·-q)) (ls.map (·-q)) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  rcases cov x hx u hu with d|s
  · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,s,by omega⟩)

private theorem recover {xs ks : List Nat} (v : Valid xs ks) :
    ((signs xs).filter (fun z => decide (0 < z))).map Int.toNat = xs := by
  let f := fun z : Int => decide (0 < z)
  have pos : (xs.map Int.ofNat).filter f = xs.map Int.ofNat := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact decide_eq_true (by change (0:Int) < (x:Int); have := v.bx _ hx; omega)
  have neg : (xs.map (fun x : Nat => -(x:Int))).filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact fun e => by have := of_decide_eq_true e; omega
  rw [signs,List.filter_append,pos,neg,List.append_nil,List.map_map]
  exact List.map_id xs

private theorem same_axis {xs ys ks ls : List Nat}
    (v : Valid xs ks) (w : Valid ys ls)
    (px : Z.Perm (signs xs)) (py : Z.Perm (signs ys)) : xs=ys := by
  have p := (((px.symm.trans py).filter (fun z => decide (0 < z))).map Int.toNat)
  rw [recover v,recover w] at p
  exact List.Perm.eq_of_sorted (by intros; omega) v.sx w.sx p

private theorem Rectangle.lookup (c : Rectangle Z R H h) {L : List Int}
    (len : L.length = 19) (sym : Symmetric L) (par : ∀ a ∈ L, a%2=0)
    (cov : Cover Z Z L L) :
    ∃ xs ks : List Nat, Valid xs ks ∧ Z.Perm (signs xs) ∧ L.Perm (0 :: signs ks) := by
  have := c.lz
  have nd := (labels_nodup c.nz c.nz (by omega) (by omega) cov (by omega)).1
  exact reduce_square c.nz nd c.lz len c.sz sym c.bz
    (fun x hx y hy => (c.pz x hx).trans (c.pz y hy).symm) par cov

private theorem Rectangle.restored (c : Rectangle Z R H h)
    {B : List Int} (sb : Symmetric B) (lb : B.length = 17)
    (pb : ∀ x ∈ B, x%2=0) {a : Int} (ea : a%2=0)
    (cov : Cover Z Z (a::(-a)::B) (a::(-a)::B)) :
    ∃ xs ks : List Nat, Valid xs ks ∧ Z.Perm (signs xs) ∧
      (a::(-a)::B).Perm (0 :: signs ks) := by
  refine c.lookup (by simp [lb]) ?_ ?_ cov
  · intro z hz
    simp only [List.mem_cons] at hz ⊢
    rcases hz with rfl|rfl|hm
    · exact .inr (.inl rfl)
    · exact .inl (by omega)
    · exact .inr (.inr (sb _ hm))
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with hz|hz|hm
    · omega
    · omega
    · exact pb _ hm

/-- Both completions use exactly the same sorted column radii.
Their labels can be read independently in the table. -/
private theorem Rectangle.squares (c : Rectangle Z R H h) :
    ∃ zs ks : List Nat, (zs,ks) ∈ table ∧ Z.Perm (signs zs) ∧
      (H.Perm (0 :: signs ks) ∨
      ∃ x ∈ Z, ∃ B : List Int, ∃ ls : List Nat,
        Symmetric B ∧ B.length = 17 ∧ H.Perm ((x-h)::(-x-h)::B) ∧
        ((x-h)::(-(x-h))::B).Perm (0 :: signs ks) ∧
        (zs,ls) ∈ table ∧ ((-x-h)::(-(-x-h))::B).Perm (0 :: signs ls)) := by
  rcases Forty.almost_square c.nz c.nh c.lz c.lh c.sz c.pz c.bz c.lifted c.zr with
    ⟨sym,cov⟩|⟨x,hx,B,sb,lb,p,cov1,cov2⟩
  · obtain ⟨zs,ks,v,pz,ph⟩ := c.lookup c.lh sym c.ph cov
    exact ⟨zs,ks,classified.mp v,pz,.inl ph⟩
  · have pb : ∀ b ∈ B, b%2=0 :=
      fun b hb => c.ph b (p.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
    have := c.pz _ c.hh
    have := c.pz _ hx
    obtain ⟨zs,ks,v,pz,pk⟩ := c.restored sb lb pb (by omega) cov1
    obtain ⟨ys,ls,w,py,pl⟩ := c.restored sb lb pb (by omega) cov2
    have e := same_axis v w pz py
    subst ys
    exact ⟨zs,ks,classified.mp v,pz,.inr ⟨x,hx,B,ls,sb,lb,p,pk,classified.mp w,pl⟩⟩

private def insertLabel (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertLabel a bs

private def sortLabels : List Int → List Int
  | [] => []
  | x :: xs => insertLabel x (sortLabels xs)

private def evenRows := table.filter fun p => p.1.all (fun n => n%2 == 0)

private def labelList (ks : List Nat) := 0 :: signs ks

private def exclusive (ks ls : List Nat) :=
  (labelList ks).filter fun u => !(labelList ls).contains u

private def mixed (zs ks ls : List Nat) : List (List Nat × Int × List Int) :=
  (exclusive ks ls).flatMap fun u =>
    ((exclusive ls ks).filter fun v => decide (u < v)).map fun v =>
      (zs, -(u+v)/2, sortLabels (v :: (labelList ks).erase (-u)))

private def entries (zs ks : List Nat) : List (List Nat × Int × List Int) :=
  ((signs zs).map fun h => (zs,h,sortLabels (labelList ks))) ++
  ((evenRows.filter fun p => p.1 == zs).flatMap fun p => mixed zs ks p.2)

private def initial := evenRows.flatMap (fun p => entries p.1 p.2)

private theorem unfold_initial : initial = Forty.initial := by rfl

private theorem insert_perm (a : Int) (xs : List Int) :
    (a :: xs).Perm (insertLabel a xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    rw [insertLabel]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap _ _ _).trans (ih.cons b)

private theorem sort_perm (xs : List Int) : xs.Perm (sortLabels xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (ih.cons a).trans (insert_perm _ _)

variable {B : List Int} {u v : Int} {zs ks ls : List Nat}

private theorem even_entry (c : Rectangle Z R H h)
    (pz : Z.Perm (signs zs)) (mem : (zs,ks) ∈ table) : (zs,ks) ∈ evenRows := by
  refine List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩
  intro n hn
  have m : (n:Int) ∈ Z := pz.symm.subset (mem_signs.mpr ⟨_,hn,.inl rfl⟩)
  exact beq_iff_eq.mpr (by have := c.pz _ m; omega)

private theorem exclusive_mem
    (pk : (u :: (-u) :: B).Perm (labelList ks))
    (pl : (v :: (-v) :: B).Perm (labelList ls))
    (ne : u ≠ v) (opp : u ≠ -v) (ub : u ∉ B) : u ∈ exclusive ks ls := by
  refine List.mem_filter.mpr ⟨pk.subset List.mem_cons_self,?_⟩
  have no : u ∉ labelList ls := by
    intro hm
    have := pl.symm.subset hm
    simp only [List.mem_cons,ne,opp,ub,or_self] at this
  simp [List.contains_iff_mem,no]

private theorem mixed_case (nk : (zs,ks) ∈ evenRows) (nl : (zs,ls) ∈ evenRows)
    (nd : H.Nodup) (ph : H.Perm (u :: v :: B))
    (pk : (u :: (-u) :: B).Perm (labelList ks))
    (pl : (v :: (-v) :: B).Perm (labelList ls))
    (lt : u < v) (s : u+v = -2*h) (nh : h ≠ 0) :
    ∃ hs, (zs,h,hs) ∈ initial ∧ H.Perm hs := by
  have m := ph.nodup nd
  rw [List.nodup_cons,List.mem_cons,List.nodup_cons] at m
  have eu := exclusive_mem pk pl (by omega) (by omega) (fun e => m.1 (.inr e))
  have ev := exclusive_mem pl pk (by omega) (by omega) m.2.1
  refine ⟨sortLabels (v :: (labelList ks).erase (-u)),?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(zs,ks),nk,List.mem_append.mpr (.inr ?_)⟩
    refine List.mem_flatMap.mpr ⟨(zs,ls),List.mem_filter.mpr ⟨nl,by simp⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨u,eu,List.mem_map.mpr ⟨v,List.mem_filter.mpr
      ⟨ev,decide_eq_true lt⟩,?_⟩⟩
    change (zs, -(u+v)/2, sortLabels (v :: (labelList ks).erase (-u))) = _
    rw [show -(u+v)/2 = h by omega]
  · have take : ((-u) :: u :: B).Perm (labelList ks) :=
      (List.Perm.swap _ _ _).trans pk
    have rest := take.erase (-u)
    rw [List.erase_cons_head] at rest
    exact (ph.trans (List.Perm.swap _ _ _)).trans ((rest.cons v).trans (sort_perm _))

/-- The row and the even labels are recovered up to ordering. -/
private theorem Rectangle.listed (c : Rectangle Z R H h) :
    ∃ zs hs, (zs,h,hs) ∈ initial ∧ Z.Perm (signs zs) ∧ H.Perm hs := by
  obtain ⟨xs,us,m,pz,alt⟩ := c.squares
  have nk := even_entry c pz m
  refine ⟨xs,?_⟩
  rcases alt with ph|⟨x,hx,bs,vs,_,_,ph,pk,mv,pl⟩
  · refine ⟨sortLabels (labelList us),?_,pz,ph.trans (sort_perm _)⟩
    refine List.mem_flatMap.mpr ⟨(xs,us),nk,List.mem_append.mpr (.inl ?_)⟩
    exact List.mem_map.mpr ⟨h,pz.subset c.hh,rfl⟩
  · have nl := even_entry c pz mv
    have nh : h ≠ 0 := fun e => c.zz0 (e ▸ c.hh)
    have xn : x ≠ 0 := fun e => c.zz0 (e ▸ hx)
    by_cases lt : x-h < -x-h
    · obtain ⟨hs,hm,hp⟩ := mixed_case nk nl c.nh ph pk pl lt (by omega) nh
      exact ⟨hs,hm,pz,hp⟩
    · obtain ⟨hs,hm,hp⟩ := mixed_case nl nk c.nh (ph.trans (List.Perm.swap _ _ _))
        pl pk (by omega) (by omega) nh
      exact ⟨hs,hm,pz,hp⟩

theorem rectangle_data {Z R H : List Int} {p : Int}
    (nz : Z.Nodup) (nr : R.Nodup) (nh : H.Nodup)
    (lz : Z.length=20) (lr : R.length=19) (lh : H.length=19)
    (sz : Symmetric Z) (pz : ∀ x ∈ Z, x%2=0)
    (pr : ∀ x ∈ R, x%2=p) (ph : ∀ x ∈ H, x%2=p)
    (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (cz : Cover Z R H H) :
    ∃ (zs : List Nat) (h : Int) (hs : List Int) (q : Int),
      (zs,h,hs) ∈ Forty.initial ∧ Z.Perm (signs zs) ∧
      (R.map (·-q)).Perm ((signs zs).erase h) ∧
      (H.map (·-q)).Perm hs ∧ q%2=p ∧ h∈Z := by
  let a := p-1
  have odd {xs : List Int} (par : ∀ x ∈ xs, x%2=p) :
      ∀ y ∈ xs.map (·-a), y%2=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have := par _ hx
    unfold a
    omega
  obtain ⟨z,r,s⟩ := split_four nz (sub_nd nr a) (sub_nd nh a) lz
    (by rw [List.length_map,lr]) (by rw [List.length_map,lh]) sz pz (odd pr) (odd ph)
    bz (sub_cover cz a)
  obtain ⟨t,h,ot,_,hh,lifted,_⟩ := s.lift
  let q := a+t
  have pq : q%2=p := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < R.length by omega)
    have := pr _ hx
    unfold q a
    omega
  have e : (fun x : Int => x-a-t) = (fun x => x-q) := by
    funext x
    unfold q
    omega
  rw [List.map_map,Function.comp_def,e] at lifted
  have c : Rectangle Z (R.map (·-q)) (H.map (·-q)) h := by
    refine ⟨nz,sub_nd nh q,lz,by rw [List.length_map,lh],sz,?_,pz,?_,?_,
      lifted,sub_cover cz q,hh⟩
    · exact symmetric_no_zero nz sz (by rw [lz])
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have := ph _ hx
      omega
    · intro x hx
      have := bz _ hx
      omega
  obtain ⟨zs,hs,m,pz',ph'⟩ := c.listed
  have pr' := (lifted.symm.trans pz').erase h
  rw [List.erase_cons_head] at pr'
  rw [unfold_initial] at m
  exact ⟨zs,h,hs,q,m,pz',pr',ph',pq,hh⟩

end Queen75.Lift
