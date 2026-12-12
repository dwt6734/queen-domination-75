import Queen75.ThirdRectangles

/-!
# Part III. Centring the regular odd subgrid

The two centres are obtained from square reflection. The same lists
of nine labels cover the other rectangle. The resulting bound on the
union of the two translated column classes bounds the number of chains.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI

def ends (W : List Int) (p : Int) := W.filter (fun x => !(W.contains (x+p)))

theorem mem_ends {W : List Int} {x p : Int} :
    x ∈ ends W p ↔ x ∈ W ∧ x+p ∉ W := by
  simp [ends]

structure Normalized (X W F L : List Int) (g : Int) : Prop where
  pos : 0<g
  odd : g%2=1
  len : W.length=10
  other : F.length=8
  labels : L.length=9
  nd : W.Nodup
  nf : F.Nodup
  nl : L.Nodup
  sw : Symmetric W
  sl : Symmetric L
  residue : ∀ x ∈ W, ∀ y ∈ W, x%4=y%4
  bound : ∀ x ∈ W, -37+g≤x ∧ x≤37-g
  cols : ∀ x : Int, x ∈ X ↔ x-g ∈ W ∨ x+g ∈ W
  grid : Cover W W L L
  cross : ∀ x : Int, x-2*g ∈ W ∨ x+2*g ∈ W → ∀ y ∈ F, y-x ∈ L ∨ y+x ∈ L

theorem Normalized.few {X W F L : List Int} {g : Int} (c : Normalized X W F L g) :
    (ends W (4*g)).length≤2 := by
  let E := ends W (4*g)
  let A := W.map (·-2*g)
  let B := E.map (·+2*g)
  have m : A.Nodup := by
    rw [show A=W.map (·-2*g) by rfl,List.Nodup,List.pairwise_map]
    exact c.nd.imp (by intros; omega)
  have n : B.Nodup := by
    rw [show B=E.map (·+2*g) by rfl,List.Nodup,List.pairwise_map]
    have : E.Nodup := c.nd.sublist List.filter_sublist
    exact this.imp (by intros; omega)
  have nd : (A++B).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨m,n,?_⟩
    intro x hx y hy eq
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,f⟩ := List.mem_map.mp hy
    exact (mem_ends.mp hu).2 (by rw [show u+4*g=t by omega]; exact ht)
  have cov : Cover (A++B) F L L := by
    intro x hx
    apply c.cross x
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp a
      exact .inr (by rw [Int.sub_add_cancel]; exact ht)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp b
      exact .inl (by rw [Int.add_sub_cancel]; exact (mem_ends.mp hu).1)
  have l : (A++B).length = 10 + (ends W (4*g)).length := by simp [A,B,E,c.len]
  have b := part4_bound nd c.nf cov (by omega) (by rw [c.other]; decide)
  rw [l,c.other,c.labels] at b
  omega

private theorem centred_mem {l : List Int} {q x : Int} :
    x ∈ l.map (·-q) ↔ x+q ∈ l := by
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    rwa [Int.sub_add_cancel]
  · intro hm
    exact List.mem_map.mpr ⟨_,hm,by omega⟩

private theorem centred_nd {l : List Int} (n : l.Nodup) (q : Int) :
    (l.map (·-q)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact n.imp (by intro x y ne; omega)

def moved (xs : List Int) (c : Int) := xs.map (·-c)

variable {qs : List Cell} {i j : Nat} {a z r d s : Int}

theorem Rectangles.normalize (w : Rectangles qs i j a z r d s)
    (ld : (part4 (D qs i j a) d).length=9) :
    ∃ u v g : Int, u%2=1 ∧ v%2=0 ∧ (g=u ∨ g= -u) ∧
    Normalized (X qs i a) (moved (part4 (X qs i a) z) u)
      (moved (part4 (R qs j) (r+2)) v) (moved (part4 (D qs i j a) d) (v-u)) g ∧
    (∀ t : Int, t ∈ moved (part4 (R qs j) r) v ↔ t ∈ moved (part4 (X qs i a) z) u) ∧
    (∀ t : Int, t ∈ moved (part4 (S qs i j a) s) (v+u) ↔
      t ∈ moved (part4 (D qs i j a) d) (v-u)) := by
  let xs := part4 (X qs i a) z
  let ys := part4 (R qs j) r
  let fs := part4 (R qs j) (r+2)
  let ds := part4 (D qs i j a) d
  let ss := part4 (S qs i j a) s
  have nx : xs.Nodup := part4_nd w.b.ax.nd _
  have ny : ys.Nodup := part4_nd (shifted_nd _ _ _) _
  have nf : fs.Nodup := part4_nd (shifted_nd _ _ _) _
  have lx : xs.length=10 := w.x
  have ly : ys.length=10 := w.no_nine ld
  have lf : fs.length=8 := by have := w.rsum; have := w.no_nine ld; unfold fs; omega
  have ld' : ds.length=9 := ld
  have ls : ss.length=9 := by have := w.supply; unfold ss; omega
  have cov : Cover xs ys ds ss := w.first
  obtain ⟨h,k,rec⟩ := square nx ny cov (by omega) (.inl ld') (by omega) (by omega)
  have px : ∀ x ∈ xs, x%4=z%4 := fun _ hx => (part4_mem.mp hx).2
  have py : ∀ y ∈ ys, y%4=r%4 := fun _ hy => (part4_mem.mp hy).2
  obtain ⟨u,eu,_⟩ := rec.col.integral (by omega) (by
    intro x hx y hy; have := px x hx; have := px y hy; omega)
  obtain ⟨v,ev,_⟩ := rec.row.integral (by omega) (by
    intro x hx y hy; have := py x hx; have := py y hy; omega)
  have pu : u%2=1 := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by omega : 0<xs.length)
    have := px _ hx
    have := px _ (rec.col.2.1 x hx)
    have := w.pz
    omega
  have pv : v%2=0 := by
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (by omega : 0<ys.length)
    have := py _ hy
    have := py _ (rec.row.2.1 y hy)
    have := w.pr
    omega
  let W := moved xs u
  let F := moved fs v
  let L := moved ds (v-u)
  let g := if u>0 then u else -u
  have pg : 0<g ∧ g%2=1 ∧ (g=u ∨ g= -u) := by unfold g; split <;> omega
  have sw : Symmetric W := by
    intro x hx
    exact centred_mem.mpr (by
      rw [show -x+u=h-(x+u) by omega]
      exact rec.col.2.1 _ (centred_mem.mp hx))
  have sl : Symmetric L := by
    intro x hx
    have m : 2*(x+(v-u))-(k-h) ∈ doubled (k-h) ds :=
      List.mem_map.mpr ⟨_,centred_mem.mp hx,rfl⟩
    obtain ⟨t,ht,e⟩ := List.mem_map.mp (rec.symD _ m)
    exact List.mem_map.mpr ⟨t,ht,by omega⟩
  have yz (t : Int) : t ∈ moved ys v ↔ t ∈ W := by
    constructor
    · intro ht
      have m : 2*(t+v)-k ∈ doubled k ys := List.mem_map.mpr ⟨_,centred_mem.mp ht,rfl⟩
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (rec.axes.symm.subset m)
      exact List.mem_map.mpr ⟨x,hx,by omega⟩
    · intro ht
      have m : 2*(t+u)-h ∈ doubled h xs := List.mem_map.mpr ⟨_,centred_mem.mp ht,rfl⟩
      obtain ⟨y,hy,e⟩ := List.mem_map.mp (rec.axes.subset m)
      exact List.mem_map.mpr ⟨y,hy,by omega⟩
  have sd (t : Int) : t ∈ moved ss (v+u) ↔ t ∈ L := by
    unfold L moved
    rw [centred_mem,centred_mem,rec.col.2.2,show t+(v-u)+h=t+(v+u) by omega]
  have full (t : Int) : t ∈ X qs i a ↔ t-u ∈ W ∨ t+u ∈ W := by
    constructor
    · intro ht
      have e := (w.b.xb _ ht).2.2.trans w.o.1
      have := w.pz
      by_cases k : t%4=z%4
      · exact .inl (List.mem_map.mpr ⟨_,part4_mem.mpr ⟨ht,k⟩,rfl⟩)
      · have m : -t-u ∈ W :=
          List.mem_map.mpr ⟨_,part4_mem.mpr ⟨w.b.ax.sym _ ht,by omega⟩,rfl⟩
        exact .inr (by rw [show t+u= -(-t-u) by omega]; exact sw _ m)
    · rintro (m|m)
      · have h' := (part4_mem.mp (centred_mem.mp m)).1
        rwa [Int.sub_add_cancel] at h'
      · have h' := (part4_mem.mp (centred_mem.mp (sw _ m))).1
        have t' := w.b.ax.sym _ h'
        rwa [show -(-(t+u)+u)=t by omega] at t'
  have gc (t : Int) : t ∈ X qs i a ↔ t-g ∈ W ∨ t+g ∈ W := by
    rw [full]
    rcases pg.2.2 with e|e
    · rw [e]
    · rw [e,Int.sub_neg,← Int.sub_eq_add_neg,Or.comm]
  have shift (x y : Int) (h : (y+v)-(x+u) ∈ ds ∨ (y+v)+(x+u) ∈ ss) :
      y-x ∈ L ∨ y+x ∈ L := by
    rcases h with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr ((sd _).mp (List.mem_map.mpr ⟨_,h,by omega⟩))
  have cross (x : Int) (hx : x+2*u ∈ W) (y : Int) (hy : y ∈ F) :
      y-x ∈ L ∨ y+x ∈ L := by
    have m : x+u ∈ X qs i a := (full _).mpr (.inr (by rw [show x+u+u=x+2*u by omega]; exact hx))
    have pe := (part4_mem.mp (centred_mem.mp hx)).2
    have hit : x+u ∈ part4 (X qs i a) (z+2) := part4_mem.mpr ⟨m,by omega⟩
    exact shift x y (w.second _ hit _ (centred_mem.mp hy))
  refine ⟨u,v,g,pu,pv,pg.2.2,?_,yz,sd⟩
  refine ⟨pg.1,pg.2.1,by simp [moved,lx,xs] <;> exact w.x,
    by rw [moved,List.length_map]; exact lf,by rw [moved,List.length_map]; exact ld,
    centred_nd nx _,centred_nd nf _,centred_nd rec.ndD _,sw,sl,?_,?_,gc,?_,?_⟩
  · intro x hx y hy
    have := px _ (centred_mem.mp hx)
    have := px _ (centred_mem.mp hy)
    omega
  · intro x hx
    have l := w.b.xb (x-g) ((gc _).mpr (.inr (by rwa [Int.sub_add_cancel])))
    have t := w.b.xb (x+g) ((gc _).mpr (.inl (by rwa [Int.add_sub_cancel])))
    omega
  · intro x hx y hy
    exact shift x y (cov _ (centred_mem.mp hx) _ (centred_mem.mp ((yz _).mpr hy)))
  · intro x hx y hy
    have h : x+2*u ∈ W ∨ -x+2*u ∈ W := by
      rcases pg.2.2 with e|e <;> rcases hx with m|m
      · exact .inr (by rw [show -x+2*u= -(x-2*g) by omega]; exact sw _ m)
      · exact .inl (by rwa [e] at m)
      · exact .inl (by rw [show x+2*u=x-2*g by omega]; exact m)
      · exact .inr (by rw [show -x+2*u= -(x+2*g) by omega]; exact sw _ m)
    rcases h with h|h
    · exact cross _ h _ hy
    · have v := cross _ h _ hy
      rwa [Int.sub_neg,← Int.sub_eq_add_neg,Or.comm] at v

end Queen75.Third
