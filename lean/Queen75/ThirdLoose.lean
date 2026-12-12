import Queen75.ThirdRectangles

/-!
# Orienting the two 10 by 9 grids with unequal label counts

Reflect both column sets when needed to put ten difference labels
and eight sum labels in the two common lists. The original row
classes stay fixed. Their coordinates are in [-38,36] because
the selected row parity is odd in this branch.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI

structure Pair108 (x y t ds ss : List Int) : Prop where
  nx : x.Nodup
  ny : y.Nodup
  nt : t.Nodup
  lx : x.length = 10
  ly : y.length = 9
  lt : t.length = 9
  ld : ds.length = 10
  ls : ss.length = 8
  first : Cover x y ds ss
  second : Cover (x.map Neg.neg) t ds ss
  bx : ∀ u ∈ x, -37 ≤ u ∧ u ≤ 37
  by' : ∀ u ∈ y, -38 ≤ u ∧ u ≤ 36
  bt : ∀ u ∈ t, -38 ≤ u ∧ u ≤ 36
  px : ∀ u ∈ x, u%2=1
  py : ∀ u ∈ y, u%2=0
  pt : ∀ u ∈ t, u%2=0
  pd : ∀ u ∈ ds, u%2=1
  ps : ∀ u ∈ ss, u%2=1
  modX : ∀ u ∈ x, ∀ v ∈ x, u%4=v%4
  modY : ∀ u ∈ y, ∀ v ∈ y, u%4=v%4
  modT : ∀ u ∈ t, ∀ v ∈ t, u%4=v%4
  modD : ∀ u ∈ ds, ∀ v ∈ ds, u%4=v%4
  modS : ∀ u ∈ ss, ∀ v ∈ ss, u%4=v%4
  opp : ∀ u ∈ y, ∀ v ∈ t, u%4 ≠ v%4

private theorem reflect_x {x y ds ss : List Int} (c : Cover x y ds ss) :
    Cover (x.map Neg.neg) y ss ds := by
  intro u hu v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
  rw [show v - -w = v+w by omega,show v + -w = v-w by omega]
  exact (c _ hw _ hv).symm

variable {qs : List Cell} {i j : Nat} {a z r d s : Int}

private theorem build_pair (w : Rectangles qs i j a z r d s)
    (yr : (part4 (R qs j) r).length=9) (tr : (part4 (R qs j) (r+2)).length=9)
    {x ds ss : List Int} {m u v : Int}
    (nx : x.Nodup) (lx : x.length = 10) (ld : ds.length = 10) (ls : ss.length = 8)
    (bx : ∀ k ∈ x, -37 ≤ k ∧ k ≤ 37)
    (mx : ∀ k ∈ x, k%4=m%4) (md : ∀ k ∈ ds, k%4=u%4) (ms : ∀ k ∈ ss, k%4=v%4)
    (pm : m%2=1) (pu : u%2=1) (pv : v%2=1)
    (first : Cover x (part4 (R qs j) r) ds ss)
    (second : Cover (x.map Neg.neg) (part4 (R qs j) (r+2)) ds ss) :
    Pair108 x (part4 (R qs j) r) (part4 (R qs j) (r+2)) ds ss := by
  have n : (R qs j).Nodup := shifted_nd _ _ _
  have rb (b : Int) (k : Int) (hk : k ∈ part4 (R qs j) b) : -38 ≤ k ∧ k ≤ 36 := by
    have j1 := w.o.2.2.1
    have := shifted_range (part4_mem.mp hk).1
    omega
  have pr := w.pr
  refine ⟨nx,part4_nd n _,part4_nd n _,lx,yr,tr,ld,ls,first,second,bx,rb _,rb _,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk; have := mx k hk; omega
  · intro k hk; have := (part4_mem.mp hk).2; omega
  · intro k hk; have := (part4_mem.mp hk).2; omega
  · intro k hk; have := md k hk; omega
  · intro k hk; have := ms k hk; omega
  · exact fun _ hk _ hl => (mx _ hk).trans (mx _ hl).symm
  · exact fun _ hk _ hl => (part4_mem.mp hk).2.trans (part4_mem.mp hl).2.symm
  · exact fun _ hk _ hl => (part4_mem.mp hk).2.trans (part4_mem.mp hl).2.symm
  · exact fun _ hk _ hl => (md _ hk).trans (md _ hl).symm
  · exact fun _ hk _ hl => (ms _ hk).trans (ms _ hl).symm
  · intro k hk l hl
    have := (part4_mem.mp hk).2
    have := (part4_mem.mp hl).2
    omega

theorem Rectangles.loose (w : Rectangles qs i j a z r d s)
    (yr : (part4 (R qs j) r).length=9) (tr : (part4 (R qs j) (r+2)).length=9)
    (counts : ((part4 (D qs i j a) d).length=8 ∧ (part4 (S qs i j a) s).length=10) ∨
      ((part4 (D qs i j a) d).length=10 ∧ (part4 (S qs i j a) s).length=8)) :
    ∃ x ds ss, (x.Perm (part4 (X qs i a) z) ∨ x.Perm ((part4 (X qs i a) z).map Neg.neg)) ∧
      Pair108 x (part4 (R qs j) r) (part4 (R qs j) (r+2)) ds ss := by
  let xs := part4 (X qs i a) z
  have pz := w.pz
  have := w.pr
  have := w.pd
  have := w.ps
  have pd : d%2=1 := by omega
  have ps : s%2=1 := by omega
  have nx : xs.Nodup := part4_nd w.b.ax.nd z
  have bx : ∀ x ∈ xs, -37 ≤ x ∧ x ≤ 37 := by
    intro x hx
    have := w.b.xb _ (part4_mem.mp hx).1
    omega
  have mx : ∀ x ∈ xs, x%4=z%4 := fun _ hx => (part4_mem.mp hx).2
  have md : ∀ x ∈ part4 (D qs i j a) d, x%4=d%4 := fun _ hx => (part4_mem.mp hx).2
  have ms : ∀ x ∈ part4 (S qs i j a) s, x%4=s%4 := fun _ hx => (part4_mem.mp hx).2
  have sec : Cover (xs.map Neg.neg) (part4 (R qs j) (r+2))
      (part4 (D qs i j a) d) (part4 (S qs i j a) s) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have := mx u hu
    exact w.second _ (part4_mem.mpr ⟨w.b.ax.sym _ (part4_mem.mp hu).1,by omega⟩) _ hy
  rcases counts with ⟨ld,ls⟩|⟨ld,ls⟩
  · have nm : (xs.map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact nx.imp (by intro u v e; change -u ≠ -v; omega)
    refine ⟨xs.map Neg.neg,_,_,.inr (.refl _),build_pair w yr tr (m:= -z) nm
      (by rw [List.length_map]; exact w.x) ls ld ?_ ?_ ms md (by omega) ps pd
      (reflect_x w.first) (reflect_x sec)⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have := bx u hu
      omega
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have := mx u hu
      omega
  · exact ⟨xs,_,_,.inl (.refl _),build_pair w yr tr nx w.x ld ls bx mx md ms pz pd ps w.first sec⟩

end Queen75.Third

