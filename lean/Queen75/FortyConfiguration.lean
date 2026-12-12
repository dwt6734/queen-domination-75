import Queen75.FortyBoard
import Queen75.FortyLift
import Queen75.FortySym
import Queen75.Radii
import Queen75.SquareRadii

/-!
# Translating the forty-column grid

The lifted nineteenth row identifies the entire even column set.
All four covers use the same vertical translation. The completed
symmetric squares are then read in the certified radii table.
-/
namespace Queen75.Forty
open Queen75.Imbalance Queen75.ZI Queen75.Radii
open Queen75.Even (sq)

structure Config (Z W R T H J : List Int) (h q : Int) : Prop where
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
  pr : ∀ r ∈ R, r%2 = 0
  pt : ∀ t ∈ T, t%2 = 1
  ph : ∀ h ∈ H, h%2 = 0
  pj : ∀ u ∈ J, u%2 = 1
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  bw : ∀ w ∈ W, -37 ≤ w ∧ w ≤ 37
  br : ∀ r ∈ R, -37 ≤ r ∧ r ≤ 37
  bt : ∀ t ∈ T, -74 ≤ t ∧ t ≤ 74
  bh : ∀ h ∈ H, -112 ≤ h ∧ h ≤ 112
  bj : ∀ u ∈ J, -112 ≤ u ∧ u ≤ 112
  zr : Cover Z R H H
  wr : Cover W R J J
  zt : Cover Z T J J
  wt : Cover W T H H
  sumZ : Z.sum = 0
  sumW : W.sum = 0

  total : R.sum + T.sum + H.sum + J.sum = -75*q
  lower : 70300 + 75*(q*q) ≤ sq Z + sq W + sq R + sq T + sq H + sq J
  lifted : Z.Perm (h :: R)
  odd : q%2=1
  hh : h ∈ Z
  h0 : 0 ∈ H

variable {Z W R T H J : List Int} {h q : Int}

private theorem sub_nd {xs : List Int} (nx : xs.Nodup) (q : Int) :
    (xs.map (·-q)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact nx.imp (by intros; omega)

private theorem sub_sum (xs : List Int) (q : Int) :
    (xs.map (·-q)).sum = xs.sum - (xs.length:Int)*q := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,Int.ofNat_succ,
      Int.add_mul,Int.one_mul]
    omega

private theorem sub_cover {xs ys ls : List Int} (cov : Cover xs ys ls ls) (q : Int) :
    Cover xs (ys.map (·-q)) (ls.map (·-q)) (ls.map (·-q)) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  rcases cov x hx u hu with d|s
  · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,s,by omega⟩)

/-- The eighteen fully paired rows include two reflected partners,
so their midpoint q belongs to the original board interval. -/
private theorem q_bounds (g : Grid Z W R T H J)
    (p : Z.Perm (h :: R.map (·-q))) : -37 ≤ q ∧ q ≤ 37 := by
  have ex : ∃ r ∈ R, q-r ≠ h := by
    apply Classical.byContradiction
    intro no
    have sub : R ⊆ [q-h] := by
      intro r hr
      have e : q-r=h := Classical.byContradiction fun ne => no ⟨r,hr,ne⟩
      exact List.mem_singleton.mpr (by omega)
    have := size_subset g.nr sub
    rw [g.lr,List.length_singleton] at this
    omega
  obtain ⟨r,hr,ne⟩ := ex
  have hm : r-q ∈ Z := p.symm.subset
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hr,rfl⟩))
  have hn := (List.mem_cons.mp (p.subset (g.sz _ hm))).resolve_left (by omega)
  obtain ⟨s,hs,e⟩ := List.mem_map.mp hn
  have := g.br _ hr
  have := g.br _ hs
  omega

theorem Grid.reduce (g : Grid Z W R T H J) :
    ∃ h q : Int, Config Z W (R.map (·-q)) (T.map (·-q)) (H.map (·-q)) (J.map (·-q)) h q := by
  obtain ⟨z,r,s⟩ := g.split
  obtain ⟨q,h,odd,_,hh,p,_,sy,_⟩ := s.lift
  have qb := q_bounds g p
  have hc : 0 ∈ H.map (·-q) := by
    have nd : (part4 H (r-z)).Nodup := g.nh.sublist List.filter_sublist
    have he : 0 ∈ (part4 H (r-z)).map (·-q) := by
      apply Classical.byContradiction
      intro nz
      have e := symmetric_even (sub_nd nd q) sy nz
      rw [List.length_map,s.labels] at e
      omega
    obtain ⟨t,ht,e⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨t,(List.mem_filter.mp ht).1,e⟩
  refine ⟨h,q,g.lz,g.lw,by rw [List.length_map,g.lr],by rw [List.length_map,g.lt],
    by rw [List.length_map,g.lh],by rw [List.length_map,g.lj],g.nz,g.nw,sub_nd g.nr q,
    sub_nd g.nt q,sub_nd g.nh q,sub_nd g.nj q,g.sz,g.sw,g.zz0,g.ww0,g.pz,g.pw,
    ?_,?_,?_,?_,g.bz,g.bw,?_,?_,?_,?_,sub_cover g.zr q,sub_cover g.wr q,
    sub_cover g.zt q,sub_cover g.wt q,g.sumZ,g.sumW,?_,g.translated q,p,odd,hh,hc⟩
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.pr _ hu; omega
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.pt _ hu; omega
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.ph _ hu; omega
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.pj _ hu; omega
  · exact fun t ht => g.bz _ (p.symm.subset (List.mem_cons_of_mem _ ht))
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.bt _ hu; omega
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.bh _ hu; omega
  · intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht; have := g.bj _ hu; omega
  · rw [sub_sum,sub_sum,sub_sum,sub_sum,g.lr,g.lt,g.lh,g.lj]
    have := g.total
    omega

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

private theorem Config.lookup (c : Config Z W R T H J h q) {L : List Int}
    (len : L.length = 19) (sym : Symmetric L) (par : ∀ a ∈ L, a%2=0)
    (cov : Cover Z Z L L) :
    ∃ xs ks : List Nat, Valid xs ks ∧ Z.Perm (signs xs) ∧ L.Perm (0 :: signs ks) := by
  have := c.lz
  have nd := (labels_nodup c.nz c.nz (by omega) (by omega) cov (by omega)).1
  exact reduce_square c.nz nd c.lz len c.sz sym c.bz
    (fun x hx y hy => (c.pz x hx).trans (c.pz y hy).symm) par cov

private theorem Config.restored (c : Config Z W R T H J h q)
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
theorem Config.squares (c : Config Z W R T H J h q) :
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

end Queen75.Forty
