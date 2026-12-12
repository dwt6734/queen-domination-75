import Queen75.LiftRectangle
import Queen75.LiftVariance

/-!
# Two completions of the same even column set

Each pair of a row class and a label class gives an entry of the
528-triple table. The sorted positive column lists coincide. After
translating the two classes separately, only the difference d of
their translation parameters occurs in the remaining constraints.
-/
namespace Queen75.Lift
open Queen75.Even (sq)
open Queen75.Radii

structure Duo (W : List Int) (zs : List Nat) (h k : Int) (hs js : List Int) (d : Int) : Prop where
  nw : W.Nodup
  lw : W.length=18
  bw : ∀ w ∈ W, -37 ≤ w ∧ w ≤ 37
  pw : ∀ w ∈ W, w%2=1
  bz : ∀ z ∈ signs zs, -37 ≤ z ∧ z ≤ 37
  bh : ∀ x ∈ hs, -74 ≤ x ∧ x ≤ 74
  bj : ∀ x ∈ js, -74 ≤ x ∧ x ≤ 74
  first : (zs,h,hs) ∈ Forty.initial
  second : (zs,k,js) ∈ Forty.initial
  odd : d%2=1
  bd : -74 ≤ d ∧ d ≤ 74
  wh : ∀ w ∈ W, ∀ z ∈ signs zs, z ≠ k → z+d-w ∈ hs ∨ z+d+w ∈ hs
  wj : ∀ w ∈ W, ∀ z ∈ signs zs, z ≠ h → z+(-d)-w ∈ js ∨ z+(-d)+w ∈ js
  width : ∀ z ∈ signs zs, z ≠ h → ∀ y ∈ signs zs, y ≠ k →
    y+d-z ≤ 74 ∧ -74 ≤ y+d-z
  energy : 70300 ≤ 3*sq (signs zs) + sq W + sq hs + sq js - h*h - k*k +
    19*d*d + d*((js.sum-k)-(hs.sum-h))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 25000 in
private theorem table_props : Forty.initial.all (fun e =>
    decide (e.1.Pairwise (· < ·)) && e.1.all (fun z => decide (0 < z)) &&
    e.2.2.all (fun t => decide (-74 ≤ t ∧ t ≤ 74))) = true := by decide +kernel

private theorem props {zs : List Nat} {h : Int} {hs : List Int} (a : (zs,h,hs) ∈ Forty.initial) :
    (zs.Pairwise (· < ·) ∧ ∀ z ∈ zs, 0 < z) ∧ (∀ t ∈ hs, -74 ≤ t ∧ t ≤ 74) := by
  have m := List.all_eq_true.mp table_props (zs,h,hs) a
  simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using m

private theorem recover {xs : List Nat} (p : ∀ x ∈ xs, 0 < x) :
    ((signs xs).filter (fun z => decide (0 < z))).map Int.toNat = xs := by
  let f := fun z : Int => decide (0 < z)
  have pos : (xs.map Int.ofNat).filter f = xs.map Int.ofNat := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact decide_eq_true (by change (0:Int) < (x:Int); have := p _ hx; omega)
  have neg : (xs.map (fun x : Nat => -(x:Int))).filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact fun e => by have := of_decide_eq_true e; omega
  rw [signs,List.filter_append,pos,neg,List.append_nil,List.map_map]
  exact List.map_id xs

private theorem common {xs ys : List Nat} {a b : Int} {hs js : List Int}
    (u : (xs,a,hs) ∈ Forty.initial) (v : (ys,b,js) ∈ Forty.initial)
    (eq : (signs xs).Perm (signs ys)) : xs=ys := by
  have p := (eq.filter (fun z => decide (0 < z))).map Int.toNat
  obtain ⟨sx,px⟩ := (props u).1
  obtain ⟨sy,py⟩ := (props v).1
  rw [recover px,recover py] at p
  exact List.Perm.eq_of_sorted (by intros; omega) sx sy p

private theorem restore {Z : List Int} {zs : List Nat} {a : Int} {ys : List Int}
    (pz : Z.Perm (signs zs)) (ha : a ∈ Z) (r : ys.Perm ((signs zs).erase a)) :
    Z.Perm (a::ys) :=
  pz.trans ((List.perm_cons_erase (pz.subset ha)).trans (r.symm.cons a))

private theorem centre_bound {Z Y : List Int} {h q : Int}
    (ny : Y.Nodup) (ly : Y.length = 19) (by' : ∀ y ∈ Y, -37 ≤ y ∧ y ≤ 37)
    (sz : Imbalance.Symmetric Z) (p : Z.Perm (h :: Y.map (·-q))) :
    -37 ≤ q ∧ q ≤ 37 := by
  have ex : ∃ r ∈ Y, q-r ≠ h := by
    apply Classical.byContradiction
    intro no
    have sub : Y ⊆ [q-h] := by
      intro r hr
      have e : q-r=h := Classical.byContradiction fun ne => no ⟨r,hr,ne⟩
      exact List.mem_singleton.mpr (by omega)
    have := Even.size ny sub
    rw [ly,List.length_singleton] at this
    omega
  obtain ⟨r,hr,ne⟩ := ex
  have hm : r-q ∈ Z := p.symm.subset
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hr,rfl⟩))
  have hn := (List.mem_cons.mp (p.subset (sz _ hm))).resolve_left (by omega)
  obtain ⟨s,hs,e⟩ := List.mem_map.mp hn
  have := by' _ hr
  have := by' _ hs
  omega

private theorem unshift {Y : List Int} {zs : List Nat} {q h z : Int}
    (r : (Y.map (·-q)).Perm ((signs zs).erase h)) (hz : z ∈ signs zs) (ne : z ≠ h) :
    z+q ∈ Y := by
  have m := r.symm.subset ((List.mem_erase_of_ne ne).mpr hz)
  obtain ⟨y,hy,e⟩ := List.mem_map.mp m
  rwa [show z+q=y by omega]

private theorem cross {W Y H hs : List Int} {zs : List Nat} {q h p : Int}
    (r : (Y.map (·-q)).Perm ((signs zs).erase h))
    (s : (H.map (·-p)).Perm hs) (c : ZI.Cover W Y H H) :
    ∀ w ∈ W, ∀ z ∈ signs zs, z ≠ h → z+(q-p)-w ∈ hs ∨ z+(q-p)+w ∈ hs := by
  intro w hw z hz ne
  rcases c w hw _ (unshift r hz ne) with m|m
  · exact .inl (s.subset (List.mem_map.mpr ⟨_,m,by omega⟩))
  · exact .inr (s.subset (List.mem_map.mpr ⟨_,m,by omega⟩))

theorem Grid.duo {Z W Y R H J : List Int} (g : Grid Z W Y R H J) :
    ∃ zs h k hs js d, Duo W zs h k hs js d := by
  obtain ⟨zs,h,hs,q,f,pz,py,ph,eq,hh⟩ := rectangle_data g.nz g.ny g.nh g.lz g.ly g.lh
    g.sz g.pz g.py g.ph g.bz36 g.zy
  obtain ⟨ts,k,js,p,s,pt,pr,pj,ep,hk⟩ := rectangle_data g.nz g.nr g.nj g.lz g.lr g.lj
    g.sz g.pz g.pr g.pj g.bz36 g.zr
  have same := common f s (pz.symm.trans pt)
  subst ts
  have y := restore pz hh py
  have r := restore pz hk pr
  have qb := centre_bound g.ny g.ly g.by' g.sz y
  have pb := centre_bound g.nr g.lr g.br g.sz r
  refine ⟨zs,h,k,hs,js,p-q,g.nw,g.lw,g.bw,g.pw,
    (fun _ hz => g.bz _ (pz.symm.subset hz)),(props f).2,(props s).2,
    f,s,by omega,by omega,cross pr ph g.wr,?_,?_,?_⟩
  · rw [show -(p-q)=q-p by omega]
    exact cross py pj g.wy
  · intro z hz ne u hu ne'
    have := g.by' _ (unshift py hz ne)
    have := g.br _ (unshift pr hu ne')
    omega
  · have e := g.variance y r ph pj
    rwa [show sq (signs zs) = sq Z from Even.perm_sum (pz.symm.map _)]

end Queen75.Lift
