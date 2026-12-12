import Queen75.NineteenBoard
import Queen75.Radii

/-!
# Double twenty: the centred square and both cross rectangles

The centred column and row sets of size twenty agree up to permutation.
Their first-colour labels in BOTH directions coincide up to permutation.
Unlike in the 39-by-38 case, the small axes need not be symmetric and
the second-colour labels D and S need not be the same. We use y - x.
-/
namespace Queen75.Double
open Queen75.Imbalance Queen75.BoardReflection Queen75.ZI

structure Grid (Z T R K D S : List Int) (p : Int) : Prop where
  lp : p = 0 ∨ p = 1
  lz : Z.length = 20
  lt : 17 ≤ T.length
  lr : 17 ≤ R.length
  lk : K.length = 19
  ld : D.length = 19
  ls : S.length = 19
  nz : Z.Nodup
  nt : T.Nodup
  nr : R.Nodup
  nk : K.Nodup
  sz : Symmetric Z
  sk : Symmetric K
  zz0 : 0 ∉ Z
  kk0 : 0 ∈ K
  pz : ∀ z ∈ Z, z%2=p
  pt : ∀ t ∈ T, t%2=1-p
  pr : ∀ r ∈ R, r%2=1-p
  pk : ∀ k ∈ K, k%2=0
  pd : ∀ d ∈ D, d%2=1
  ps : ∀ s ∈ S, s%2=1
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  bt : ∀ t ∈ T, -55 ≤ t ∧ t ≤ 55
  br : ∀ r ∈ R, -55 ≤ r ∧ r ≤ 55
  bk : ∀ k ∈ K, -74 ≤ k ∧ k ≤ 74
  zz : Cover Z Z K K
  tr : Cover T R K K
  tz : Cover T Z D S
  zr : Cover Z R D S
  diamT : ∀ z ∈ Z, ∀ t ∈ T, z.natAbs + t.natAbs ≤ 74
  diamR : ∀ z ∈ Z, ∀ r ∈ R, z.natAbs + r.natAbs ≤ 74

theorem Grid.cases {Z T R K D S : List Int} {p : Int} (g : Grid Z T R K D S p) :
    ∃ zs ks, (zs,ks) ∈ Radii.table ∧ Z.Perm (Radii.signs zs) ∧ K.Perm (0 :: Radii.signs ks) := by
  obtain ⟨zs,ks,v,hz,hk⟩ := Radii.reduce_square g.nz g.nk g.lz g.lk g.sz g.sk
    g.bz (fun x hx y hy => (g.pz x hx).trans (g.pz y hy).symm) g.pk g.zz
  exact ⟨zs,ks,Radii.classified.mp v,hz,hk⟩

def Z (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs i) a
def T (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs (1-i)) a
def R (qs : List Cell) (j : Nat) (b : Int) := coords (rows qs (1-j)) b
def first (qs : List Cell) (i j : Nat) := groupAt qs i j
def second (qs : List Cell) (i j : Nat) := groupAt qs (1-i) j
def K (qs : List Cell) (i j : Nat) (a b : Int) := plus (first qs i j) a b
def D (qs : List Cell) (i j : Nat) (a b : Int) := diff (second qs i j) a b
def S (qs : List Cell) (i j : Nat) (a b : Int) := plus (second qs i j) a b

structure Board (qs : List Cell) (i j : Nat) (a b : Int) : Prop where
  ok : Legal 75 qs
  dom : Dominates 75 qs
  bal : Balanced19 qs
  ci : i ≤ 1
  rj : j ≤ 1
  x20 : vc qs i = 20
  y20 : vr qs j = 20
  x17 : 17 ≤ vc qs (1-i)
  y17 : 17 ≤ vr qs (1-j)
  alpha : -18 ≤ a ∧ a ≤ 18
  beta : -18 ≤ b ∧ b ≤ 18
  both : Both (columns qs i) (rows qs j) (first qs i j) a b
  firstLen : (first qs i j).length = 19
  secondLen : (second qs i j).length = 19
  permK : (diff (first qs i j) a b).Perm (K qs i j a b)
  grid : Grid (Z qs i a) (T qs i a) (R qs j b)
    (K qs i j a b) (D qs i j a b) (S qs i j a b) (((i:Int)-(37+a))%2)

private theorem label_range {qs : List Cell} {i j : Nat} {a b z : Int}
    (ok : Legal 75 qs) (hz : z ∈ plus (groupAt qs i j) a b) :
    -74 ≤ z+a+b ∧ z+a+b ≤ 74 ∧ (z+a+b)%2 = ((i+j)%2 : Nat) := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have hp : (q.1+q.2)%2=(i+j)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  obtain ⟨qx,qy⟩ := ok.2 q (List.mem_filter.mp hq).1
  simp only [Spacing.move,Spacing.shift] at e
  omega

private theorem diff_parity {qs : List Cell} {i j : Nat} {a b z : Int}
    (hz : z ∈ diff (groupAt qs i j) a b) :
    (z+b-a)%2 = ((i+j)%2 : Nat) := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have hp : (q.1+q.2)%2=(i+j)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  simp only [Spacing.move,Spacing.shift] at e
  omega

private theorem cover_grid {qs : List Cell} {i j : Nat} {gs : List Cell}
    (dom : Dominates 75 qs) (e : groupAt qs i j = gs) (a b : Int) :
    Cover (coords (columns qs i) a) (coords (rows qs j) b) (diff gs a b) (plus gs a b) := by
  have g : GridCovered (columns qs i) (rows qs j) (groupAt qs i j) :=
    subgrid_colour (vacancy_grid dom) i j
  rw [e] at g
  exact translate_grid g _ _

theorem setup {qs : List Cell} {i j : Nat}
    (ok : Legal 75 qs) (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (ci : i ≤ 1) (rj : j ≤ 1) (x20 : vc qs i = 20) (y20 : vr qs j = 20)
    (x17 : 17 ≤ vc qs (1-i)) (y17 : 17 ≤ vr qs (1-j)) :
    ∃ a b, Board qs i j a b := by
  obtain ⟨a,b,w,al,ah,bl,bh⟩ := board_square dom bal x20 y20
  have lf : (first qs i j).length = 19 := w.cols.num
  have ls : (second qs i j).length = 19 := by
    unfold second groupAt Spacing.colour
    rcases (show (1-i+j)%2=0 ∨ (1-i+j)%2=1 by omega) with e|e
    · rw [e]; exact bal.1
    · rw [e]; exact bal.2.1
  have pk := w.cols.labels b
  have nt : (T qs i a).Nodup := shifted_nd _ _ _
  have nr : (R qs j b).Nodup := shifted_nd _ _ _
  have lt : 17 ≤ (T qs i a).length := by rw [T,coords,List.length_map]; exact x17
  have lr : 17 ≤ (R qs j b).length := by rw [R,coords,List.length_map]; exact y17
  have lk : (K qs i j a b).length = 19 := by simp only [K,plus,Spacing.S,List.length_map,lf]
  have ld : (D qs i j a b).length = 19 := by simp only [D,diff,Spacing.D,List.length_map,ls]
  have lh : (S qs i j a b).length = 19 := by simp only [S,plus,Spacing.S,List.length_map,ls]
  have ef : groupAt qs (1-i) (1-j) = first qs i j := by
    unfold first groupAt
    rw [show (1-i+(1-j))%2=(i+j)%2 by omega]
  have es : groupAt qs i (1-j) = second qs i j := by
    unfold second groupAt
    rw [show (i+(1-j))%2=(1-i+j)%2 by omega]
  have par : ((i:Int)-(37+a))%2=((j:Int)-(37+b))%2 := by
    have n := w.cols.size
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega :
      0 < (coords (columns qs i) a).length))
    have px := shifted_range hz
    have py := shifted_range (w.axes.subset hz)
    omega
  refine ⟨a,b,ok,dom,bal,ci,rj,x20,y20,x17,y17,⟨al,ah⟩,⟨bl,bh⟩,w,lf,ls,pk,?_⟩
  refine ⟨by omega,w.cols.size,lt,lr,lk,ld,lh,w.cols.nd,nt,nr,w.cols.ndS b,w.cols.sym,
    w.symS,w.cols.nz,w.zeroS,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cover_grid dom es a b,?_,?_⟩
  · intro z hz
    have := shifted_range hz
    omega
  · intro t ht
    have := shifted_range ht
    omega
  · intro r hr
    have := shifted_range hr
    omega
  · intro k hk
    have := label_range ok hk
    omega
  · intro d hd
    have := diff_parity hd
    omega
  · intro s hs
    have := label_range ok hs
    omega
  · intro z hz
    have := shifted_range hz
    have := shifted_range (w.cols.sym _ hz)
    omega
  · intro t ht
    have := shifted_range ht
    omega
  · intro r hr
    have := shifted_range hr
    omega
  · intro k hk
    have := label_range ok hk
    have := label_range ok (w.symS k hk)
    omega
  · intro x hx y hy
    exact (w.cols.cover b x hx y (w.axes.subset hy)).imp (fun h => pk.subset h) (fun h => pk.subset h)
  · intro t ht r hr
    exact (cover_grid dom ef a b t ht r hr).imp (fun h => pk.subset h) id
  · intro t ht z hz
    exact cover_grid dom (i:=1-i) (j:=j) rfl a b t ht z (w.axes.subset hz)
  · intro z hz t ht
    have := shifted_range hz
    have := shifted_range (w.cols.sym _ hz)
    have := shifted_range ht
    omega
  · intro z hz r hr
    have := shifted_range (w.axes.subset hz)
    have := shifted_range (w.axes.subset (w.cols.sym _ hz))
    have := shifted_range hr
    omega

private theorem occupied {u : Nat} {ts : List Nat} (hu : u ∈ ts) (i : Nat) (a : Int) :
    Spacing.shift (37+a) u ∉ coords (Spacing.linesOf ts i) a := by
  intro hh
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hh
  have e : v=u := by unfold Spacing.shift at eq; omega
  subst v
  exact (vacant_mem.mp (List.mem_filter.mp hv).1).2 hu

variable {qs : List Cell} {i j : Nat} {a b : Int}

/-- Neither coordinate of any queen can belong to a vacant line, in
the common centred frame. -/
theorem Board.avoids (d : Board qs i j a b) {q : Cell} (h : q ∈ qs) :
    Spacing.shift (37+a) q.1 ∉ Z qs i a ∧ Spacing.shift (37+a) q.1 ∉ T qs i a ∧
    Spacing.shift (37+b) q.2 ∉ Z qs i a ∧ Spacing.shift (37+b) q.2 ∉ R qs j b := by
  have x := List.mem_map_of_mem (f:=Prod.fst) h
  have y := List.mem_map_of_mem (f:=Prod.snd) h
  exact ⟨occupied x i a,occupied x (1-i) a,fun hz => occupied y j b (d.both.axes.subset hz),
    occupied y (1-j) b⟩

theorem Board.first_avoids (d : Board qs i j a b) {q : Cell} (h : q ∈ first qs i j) :
    Spacing.shift (37+a) q.1 ∉ Z qs i a ∧ Spacing.shift (37+a) q.1 ∉ T qs i a ∧
    Spacing.shift (37+b) q.2 ∉ Z qs i a ∧ Spacing.shift (37+b) q.2 ∉ R qs j b :=
  d.avoids (List.mem_filter.mp h).1

/-- The first-colour labels may be paired, but the pairing must avoid
all four forbidden coordinate sets. -/
theorem Board.pair (d : Board qs i j a b) (s : Int) (hs : s ∈ K qs i j a b) :
    ∃ l ∈ K qs i j a b, ∃ x y : Int, y-x=l ∧ y+x=s ∧
      x ∉ Z qs i a ∧ x ∉ T qs i a ∧ y ∉ Z qs i a ∧ y ∉ R qs j b := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  let x := Spacing.shift (37+a) q.1
  let y := Spacing.shift (37+b) q.2
  have lab : y-x ∈ diff (first qs i j) a b :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,d.permK.subset lab,x,y,rfl,rfl,d.first_avoids hq⟩

end Queen75.Double
