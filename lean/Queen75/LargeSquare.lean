import Queen75.Square
import Queen75.FourRepeat
import Queen75.Exceptional

/-!
IV.6.1 and IV.7. The column and row means are in board units, before
division by four. All centred axes and lists below are integer lists.
-/

namespace Queen75.Large

open Queen75.Four Queen75.ZI Queen75.Imbalance

def axis (l : List Nat) := l.map fun (n : Nat) => (n : Int)
def sub (l : List Int) (p : Int) := l.map fun x => x-p

def R (qs : List Cell) (i a : Nat) := axis (piece (cols qs i) a)
def U (qs : List Cell) (j b : Nat) := axis (piece (rows qs j) b)
def X (qs : List Cell) (i a : Nat) := R qs i (a+2)
def Y (qs : List Cell) (j b : Nat) := U qs j (b+2)
def D (qs : List Cell) (a b : Nat) := diffs (Spacing.colour qs 1) a b
def S (qs : List Cell) (a b : Nat) := sums (Spacing.colour qs 1) a b
def F (qs : List Cell) (a b : Nat) := D qs a (b+2)
def G (qs : List Cell) (a b : Nat) := S qs a (b+2)

structure Axes (r u ds ss : List Int) (p q : Int) : Prop where
  xMean : 10*p = r.sum
  yMean : 10*q = u.sum
  xSize : r.length = 10
  ySize : u.length = 10
  xNodup : r.Nodup
  yNodup : u.Nodup
  xSymm : Symmetric (sub r p)
  ySymm : Symmetric (sub u q)
  dSize : ds.length = 9
  sSize : ss.length = 9
  dNodup : ds.Nodup
  sNodup : ss.Nodup
  xReflect : ∀ d, d ∈ ds ↔ d+2*p ∈ ss
  yReflect : ∀ d, d ∈ ds ↔ 2*q-d ∈ ss
  agree : (sub ds (q-p)).Perm (sub ss (q+p))
  symmetric : Symmetric (sub ds (q-p))
  centre : 0 ∈ sub ds (q-p)

theorem sub_nd {l : List Int} (h : l.Nodup) (p : Int) :
    (sub l p).Nodup := by
  rw [sub,List.Nodup,List.pairwise_map]
  exact h.imp (by intros; omega)

theorem mem_sub {z p : Int} {l : List Int} : z ∈ sub l p ↔ z+p ∈ l := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simpa using hx
  · intro h
    exact List.mem_map.mpr ⟨_,h,by omega⟩

theorem perm_of_subset {l m : List Int} (h : l.Nodup) (hs : l ⊆ m)
    (hl : l.length = m.length) : l.Perm m := by
  obtain ⟨r,hr⟩ := Even.extraction _ _ h hs
  have he := hr.length_eq
  rw [List.length_append] at he
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at hr
  exact hr.symm

theorem transpose {xs ys d s : List Int} (h : Cover xs ys d s) :
    Cover ys xs (d.map Neg.neg) s := by
  intro y hy x hx
  rcases h x hx y hy with hd|hs
  · exact Or.inl (List.mem_map.mpr ⟨_,hd,by change -(y-x)=x-y; omega⟩)
  · exact Or.inr (by rwa [Int.add_comm])

theorem axis_nd {ts : List Nat} (h : ts.Nodup) : (axis ts).Nodup := by
  rw [axis,List.Nodup,List.pairwise_map]
  exact h.imp (by intros; omega)

theorem axis_cover {xs ys : List Nat} {ds ss : List Int} (c : Unpaired.Covered xs ys ds ss) :
    Cover (axis xs) (axis ys) ds ss := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact c i hi j hj

theorem residue {ts : List Nat} {a : Nat} {x : Int} (h : x ∈ axis (piece ts a)) :
    x%4 = a%4 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have := beq_iff_eq.mp (List.mem_filter.mp hz).2
  omega

theorem axis_parity (ts : List Nat) (a : Nat) :
    ∀ x ∈ axis (piece ts a), ∀ y ∈ axis (piece ts a), x%2 = y%2 := by
  intro x hx y hy
  have := residue hx
  have := residue hy
  omega

private theorem symm_of_ref {xs d s : List Int} {t : Int} (h : Reflection xs d s (2*t)) :
    Symmetric (sub xs t) := by
  intro z hz
  rw [mem_sub] at hz ⊢
  rw [show -z+t=2*t-(z+t) by omega]
  exact h.2.1 _ hz

/-- Apply the reflection theorem with the larger side first in each rectangle. -/
theorem derive {r u z t d s : List Int}
    (nr : r.Nodup) (nu : u.Nodup) (nz : z.Nodup) (nt : t.Nodup)
    (lr : r.length = 10) (lu : u.length = 10)
    (lz : z.length = 9 ∨ z.length = 10) (lt : t.length=z.length)
    (ld : d.length=9) (ls : s.length=9)
    (pr : ∀ x ∈ r, ∀ y ∈ r, x%2 = y%2)
    (pu : ∀ x ∈ u, ∀ y ∈ u, x%2 = y%2)
    (c : Cover r t d s) (c' : Cover z u d s) : ∃ p q, Axes r u d s p q := by
  obtain ⟨h,rx⟩ := reflect nr nt c (by omega) (by unfold Width; omega)
  obtain ⟨k,ry⟩ := reflect nu nz (transpose c') (by simp [ld,ls])
    (by unfold Width; rw [List.length_map]; omega)
  obtain ⟨p,rfl,hp⟩ := rx.integral (by omega) pr
  obtain ⟨q,rfl,hq⟩ := ry.integral (by omega) pu
  rw [lr] at hp
  rw [lu] at hq
  have x := rx.2.2
  have y (a : Int) : a ∈ d ↔ 2*q-a ∈ s := by
    rw [show 2*q-a = -a + 2*q by omega,← ry.2.2]
    constructor
    · exact fun ha => List.mem_map.mpr ⟨_,ha,rfl⟩
    · intro ha
      obtain ⟨b,hb,e⟩ := List.mem_map.mp ha
      change -b = -a at e
      rwa [show a=b by omega]
  have short : Cover r t (distinct d) ((distinct d).map (fun z => z+2*p)) := by
    intro a ha b hb
    rcases c a ha b hb with m|m
    · exact .inl (mem_distinct.mpr m)
    · have hs : b+a-2*p ∈ d := (x _).mpr (by rwa [show b+a-2*p+2*p=b+a by omega])
      exact .inr (List.mem_map.mpr ⟨_,mem_distinct.mpr hs,by omega⟩)
  have bound := Spacing.two_directions nr nt (by omega) (by omega) short
  rw [List.length_map] at bound
  have nd := nd_min (l := d) (by omega)
  have subeq : sub d (q-p) ⊆ sub s (q+p) := by
    intro a ha
    rw [mem_sub] at ha ⊢
    rw [show a+(q+p)=a+(q-p)+2*p by omega]
    exact (x _).mp ha
  have perm := perm_of_subset (sub_nd nd _) subeq (by simp [sub,ld,ls])
  have ns : s.Nodup := by
    have h := perm.nodup (sub_nd nd _)
    rw [sub,List.Nodup,List.pairwise_map] at h
    exact h.imp (by intros; omega)
  have sym : Symmetric (sub d (q-p)) := by
    intro a ha
    rw [mem_sub] at ha ⊢
    rw [x,show -a+(q-p)+2*p = 2*q-(a+(q-p)) by omega]
    exact (y _).mp ha
  refine ⟨p,q,hp,hq,lr,lu,nr,nu,symm_of_ref rx,symm_of_ref ry,ld,ls,nd,ns,x,y,perm,sym,?_⟩
  by_cases z0 : 0 ∈ sub d (q-p)
  · exact z0
  have he := symmetric_even (sub_nd nd _) sym z0
  simp [sub,ld] at he

/-- A shift by two modulo four corresponds to a strict half-integer
shift after rescaling. -/
structure Ten (qs : List Cell) (i j a b : Nat) (p q : Int) : Prop where
  data : Axes (R qs i a) (U qs j b) (F qs a b) (G qs a b) p q
  parity : ((p-a)%4 = 0 ∧ (q-b)%4 = 2) ∨ ((p-a)%4 = 2 ∧ (q-b)%4 = 0)
  xSize : (X qs i a).length = 9
  ySize : (Y qs j b).length = 9
  first : Cover (R qs i a) (Y qs j b) (F qs a b) (G qs a b)
  second : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b)

structure Nine (qs : List Cell) (i j a b : Nat) (p q : Int) : Prop where
  data : Axes (R qs i a) (U qs j b) (D qs a b) (S qs a b) p q
  parity : ((p-a)%4 = 0 ∧ (q-b)%4 = 0) ∨ ((p-a)%4 = 2 ∧ (q-b)%4 = 2)
  square : Cover (R qs i a) (U qs j b) (D qs a b) (S qs a b)
  minor : Cover (X qs i a) (Y qs j b) (D qs a b) (S qs a b)
  xSize : (X qs i a).length = 9
  ySize : (Y qs j b).length = 9

private theorem axis_offset {ts : List Nat} {a : Nat} {p : Int}
    (len : (axis (piece ts a)).length = 10)
    (sym : Symmetric (sub (axis (piece ts a)) p)) :
    (p-a)%4 = 0 ∨ (p-a)%4 = 2 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < (axis (piece ts a)).length by omega)
  have h : x-p ∈ sub (axis (piece ts a)) p := List.mem_map_of_mem hx
  have he := residue (mem_sub.mp (sym _ h))
  have := residue hx
  omega

theorem split_sizes {qs : List Cell} {i j a b : Nat} (sp : Split qs i j a b)
    (same : (D qs a b).length = (S qs a b).length) :
    (R qs i a).length = 10 ∧ (U qs j b).length = 10 ∧
    (X qs i a).length = 9 ∧ (Y qs j b).length = 9 := by
  have c := sp.counts
  unfold Allowed at c
  unfold D S at same
  have := sp.equal
  have := sp.equalMinor
  have := sp.sizes
  simp only [X,Y,R,U,axis,List.length_map]
  omega

theorem R_nd (qs : List Cell) (i a : Nat) : (R qs i a).Nodup :=
  axis_nd ((lines_nodup _ _).sublist List.filter_sublist)
theorem U_nd (qs : List Cell) (j b : Nat) : (U qs j b).Nodup :=
  axis_nd ((lines_nodup _ _).sublist List.filter_sublist)

theorem ten {qs : List Cell} {i j a b : Nat} (sel : SelectedGrid qs i j)
    (sp : Split qs i j a b) (hd : (D qs a b).length = 10) (hs : (S qs a b).length = 10) :
    ∃ p q, Ten qs i j a b p q := by
  obtain ⟨r,u,x,y⟩ := split_sizes sp (hd.trans hs.symm)
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    (colour_sizes sel).2 (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have cr : Cover (R qs i a) (Y qs j b) (F qs a b) (G qs a b) :=
    axis_cover (piece_cover sel.covered a (b+2))
  have cu : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
    have h := axis_cover (piece_cover sel.covered (a+2) b)
    obtain ⟨_,_,ed,es⟩ := opposite_labels (Spacing.colour qs 1) a b
    rw [ed,es] at h
    exact h
  obtain ⟨p,q,c⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
    r u (.inl x) (y.trans x.symm) (by omega) (by omega)
    (axis_parity _ _) (axis_parity _ _) cr cu
  refine ⟨p,q,c,?_,x,y,cr,cu⟩
  have h := mem_sub.mp c.centre
  have he : (0+(q-p))%4 = ((↑(b+2 : Nat):Int)-a)%4 :=
    beq_iff_eq.mp (List.mem_filter.mp h).2
  have := axis_offset r c.xSymm
  have := axis_offset u c.ySymm
  omega

theorem nine {qs : List Cell} {i j a b : Nat} (sel : SelectedGrid qs i j)
    (sp : Split qs i j a b) (hd : (D qs a b).length = 9) (hs : (S qs a b).length = 9) :
    ∃ p q, Nine qs i j a b p q := by
  obtain ⟨r,u,x,y⟩ := split_sizes sp (hd.trans hs.symm)
  have cv : Cover (R qs i a) (U qs j b) (D qs a b) (S qs a b) := axis_cover sp.covered
  obtain ⟨p,q,c⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
    r u (.inr r) (u.trans r.symm) hd hs (axis_parity _ _) (axis_parity _ _) cv cv
  refine ⟨p,q,c,?_,cv,?_,x,y⟩
  · have h := mem_sub.mp c.centre
    have he : (0+(q-p))%4 = ((b:Int)-a)%4 := beq_iff_eq.mp (List.mem_filter.mp h).2
    have := axis_offset r c.xSymm
    have := axis_offset u c.ySymm
    omega
  · have h := axis_cover (piece_cover sel.covered (a+2) (b+2))
    obtain ⟨ed,es,_⟩ := opposite_labels (Spacing.colour qs 1) a b
    rw [ed,es] at h
    exact h

theorem shifted_cover {r u ds ss x y : List Int} {p q : Int}
    (h : Axes r u ds ss p q) (c : Cover x y ds ss) :
    Cover (sub x p) (sub y q) (sub ds (q-p)) (sub ds (q-p)) := by
  intro a ha b hb
  rcases c _ (mem_sub.mp ha) _ (mem_sub.mp hb) with m|m
  · left
    rw [mem_sub,show b-a+(q-p)=b+q-(a+p) by omega]
    exact m
  · right
    apply h.agree.symm.subset
    rw [mem_sub,show b+a+(q+p)=b+q+(a+p) by omega]
    exact m

theorem Nine.agree {qs : List Cell} {i j a b : Nat} {p q : Int} (h : Nine qs i j a b p q) :
    (sub (R qs i a) p).Perm (sub (U qs j b) q) := by
  have t := h.data
  exact (centred_square (sub_nd t.xNodup p) (sub_nd t.yNodup q)
    (shifted_cover t h.square) (by simp [sub,t.xSize,t.dSize])
    (by simp [sub,t.ySize,t.dSize]) t.xSymm t.ySymm t.symmetric).1

end Queen75.Large
