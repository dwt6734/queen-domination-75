import Queen75.ThirdBoard
import Queen75.FortyConfiguration

/-!
# Part III. The even centred class

The common labels alone force a 10+9 split of the row classes. In
particular, there is no need for a second reflected axis of size 20.
The single-grid argument then reuses the completion and square
classification of Part II. Splitting and lookup follow FortySplit
and FortyConfiguration with the unused axes removed.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI Queen75.Forty Queen75.Radii

private theorem z_size {Z : List Int} (nz : Z.Nodup) (lz : Z.length=20)
    (sz : Symmetric Z) (pz : ∀ x ∈ Z, x%2=0) (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (i : Int) (hi : i%2=0) :
    0 < (part4 Z i).length ∧ (part4 Z i).length%2=0 := by
  have sym : Symmetric (part4 Z i) := by
    intro z hz
    obtain ⟨h,p⟩ := part4_mem.mp hz
    exact part4_mem.mpr ⟨sz _ h, by omega⟩
  have nn : 0 ∉ part4 Z i :=
    fun h => symmetric_no_zero nz sz (by omega) (part4_mem.mp h).1
  refine ⟨?_,symmetric_even (part4_nd nz i) sym nn⟩
  let pool := (List.range 19).map (fun n : Nat => 4*(n:Int)-36+(i+2)%4)
  have sub : part4 Z (i+2) ⊆ pool := by
    intro x hx
    obtain ⟨m,p⟩ := part4_mem.mp hx
    have := bz _ m
    exact List.mem_map.mpr ⟨((x+36)/4).toNat,List.mem_range.mpr (by omega),by omega⟩
  have := size_subset (part4_nd nz _) sub
  rw [show pool.length=19 by simp [pool]] at this
  have := part4_total i (fun x hx => (pz x hx).trans hi.symm)
  omega

private theorem product_class {Z R H : List Int} (cz : Cover Z R H H)
    (z r k : Int) (he : z%2=0) (hk : (r-z)%4=k%4) :
    Cover (part4 Z z) (part4 R r) (part4 H k) (part4 H k) := by
  have c := part4_cover cz z r
  rw [part4_eq H hk,part4_eq H (show (r+z)%4=k%4 by omega)] at c
  exact c

theorem single_split {Z R H : List Int} (nz : Z.Nodup)
    (nr : R.Nodup) (nh : H.Nodup) (lz : Z.length=20)
    (lr : R.length=19) (lh : H.length=19)
    (sz : Symmetric Z) (pz : ∀ x ∈ Z, x%2=0)
    (pr : ∀ x ∈ R, x%2=1) (ph : ∀ x ∈ H, x%2=1)
    (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (cz : Cover Z R H H) : ∃ z r : Int, Split Z R H z r := by
  have ub (i : Int) (hi : i%2=1) : (part4 R i).length ≤ 10 := by
    by_cases sm : (part4 R i).length ≤ 10
    · exact sm
    obtain ⟨p,e⟩ := z_size nz lz sz pz bz 0 rfl
    obtain ⟨p',e'⟩ := z_size nz lz sz pz bz (0+2) rfl
    have t := part4_total 0 pz
    have u := part4_total i (fun x hx => (ph x hx).trans hi.symm)
    have c := product_class cz 0 i i rfl (by omega)
    have d := product_class cz (0+2) i (i+2) rfl (by omega)
    have b := part4_bound (part4_nd nz _) (part4_nd nr _) c p (by omega)
    have b' := part4_bound (part4_nd nz _) (part4_nd nr _) d p' (by omega)
    omega
  obtain ⟨r,hr,br,sr⟩ : ∃ r : Int, r%2=1 ∧ (part4 R r).length=10 ∧
      (part4 R (r+2)).length=9 := by
    have s := part4_total 1 pr
    have b := ub 1 rfl
    have c := ub (1+2) rfl
    by_cases h : (part4 R 1).length=10
    · exact ⟨1,rfl,h,by omega⟩
    · refine ⟨1+2,rfl,by omega,?_⟩
      rw [part4_eq R (show ((1:Int)+2+2)%4=1%4 by decide)]
      omega
  obtain ⟨z,hz,ls⟩ : ∃ z : Int, z%2=0 ∧ (part4 H (r-z)).length ≤ 9 := by
    have := part4_total r (fun x hx => (ph x hx).trans hr.symm)
    by_cases h : (part4 H r).length ≤ 9
    · exact ⟨0,rfl,by simpa using h⟩
    · refine ⟨2,rfl,?_⟩
      rw [part4_eq H (show (r-2)%4=(r+2)%4 by omega)]
      omega
  have b := product_class cz z r (r-z) hz rfl
  have s := product_class cz (z+2) (r+2) (r-z) (by omega) (by omega)
  obtain ⟨zp,ze⟩ := z_size nz lz sz pz bz z hz
  obtain ⟨wp,we⟩ := z_size nz lz sz pz bz (z+2) (by omega)
  have tb := part4_bound (part4_nd nz _) (part4_nd nr _) b zp (by omega)
  have ts := part4_bound (part4_nd nz _) (part4_nd nr _) s wp (by omega)
  have zu := part4_total z (fun x hx => (pz x hx).trans hz.symm)
  have hu := part4_total (r-z) (fun x hx => (ph x hx).trans (by omega))
  exact ⟨z,r,nz,nr,nh,lz,lr,lh,sz,pz,pr,ph,hz,hr,by omega,by omega,
    br,sr,by omega,by omega,b,s,cz⟩

variable {qs : List Cell} {i j : Nat} {a : Int}

theorem Start.even_split (b : Start qs i j a) (ev : EvenType qs i j a) :
    ∃ z r : Int, Split (X qs i a) (Y qs j) (H qs i j a) z r := by
  have p : ∀ x ∈ X qs i a, x%2=0 := fun x hx => (b.xb x hx).2.2.trans ev.1
  refine single_split b.ax.nd (shifted_nd _ _ _) (b.ax.ndD _) b.ax.size b.yl b.hl
    b.ax.sym p yp ?_ ?_ (b.ax.cover _)
  · intro u hu
    rw [hp u hu,ev.1]
    decide
  · intro u hu
    have := b.xb u hu
    have := p u hu
    omega

structure Completed (Z R H : List Int) (h : Int) : Prop where
  lz : Z.length = 20
  lh : H.length = 19
  nz : Z.Nodup
  nh : H.Nodup
  sz : Symmetric Z
  pz : ∀ z ∈ Z, z%2 = 0
  ph : ∀ h ∈ H, h%2 = 0
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  zr : Cover Z R H H
  lifted : Z.Perm (h :: R)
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

theorem Start.complete (b : Start qs i j a) (ev : EvenType qs i j a) :
    ∃ q h : Int, q%2=1 ∧ Completed (X qs i a) ((Y qs j).map (·-q))
        ((Queen75.Third.H qs i j a).map (·-q)) h := by
  obtain ⟨z,r,s⟩ := b.even_split ev
  obtain ⟨q,h,odd,_,hh,p,_⟩ := s.lift
  refine ⟨q,h,odd,s.lz,by rw [List.length_map,s.lh],s.nz,sub_nd s.nh q,s.sym,s.ev,
    ?_,?_,sub_cover s.cover q,p,hh⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have := s.ph _ hu
    omega
  · exact fun x hx => ⟨(b.xb x hx).1,(b.xb x hx).2.1⟩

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

private theorem Completed.lookup (c : Completed Z R H h) {L : List Int}
    (len : L.length = 19) (sym : Symmetric L) (par : ∀ a ∈ L, a%2=0)
    (cov : Cover Z Z L L) :
    ∃ xs ks : List Nat, Valid xs ks ∧ Z.Perm (signs xs) ∧ L.Perm (0 :: signs ks) := by
  have := c.lz
  have nd := (labels_nodup c.nz c.nz (by omega) (by omega) cov (by omega)).1
  exact reduce_square c.nz nd c.lz len c.sz sym c.bz
    (fun x hx y hy => (c.pz x hx).trans (c.pz y hy).symm) par cov

private theorem Completed.restored (c : Completed Z R H h)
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
theorem Completed.squares (c : Completed Z R H h) :
    ∃ zs ks : List Nat, (zs,ks) ∈ table ∧ Z.Perm (signs zs) ∧
      (H.Perm (0 :: signs ks) ∨
      ∃ x ∈ Z, ∃ B : List Int, ∃ ls : List Nat,
        Symmetric B ∧ B.length = 17 ∧ H.Perm ((x-h)::(-x-h)::B) ∧
        ((x-h)::(-(x-h))::B).Perm (0 :: signs ks) ∧
        (zs,ls) ∈ table ∧ ((-x-h)::(-(-x-h))::B).Perm (0 :: signs ls)) := by
  rcases almost_square c.nz c.nh c.lz c.lh c.sz c.pz c.bz c.lifted c.zr with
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

end Queen75.Third
