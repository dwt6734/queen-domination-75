import Queen75.Eq19NoThree
import Queen75.FourthRegular
import Queen75.FourthRemaining

/-!
# The mixed grid with two repeated lines

The geometry of the selected mixed grid still applies with one
repetition on each axis. The differing hypothesis is isolated in
MixedGrid. Here each repetition has parity opposite the corresponding
selected axis. This keeps the two restricted occupancy lists distinct.
-/
namespace Queen75.Eq19

open Queen75.Four Queen75.Large Queen75.ZI
open Queen75.Imbalance (Symmetric)
open Queen75.Large.Central
open Queen75.Large.Paired (Mixed)
open Queen75.Radii (signs)

structure MixedGrid (qs : List Cell) (i j : Nat) : Prop where
  opposite : i+j=1
  matching : (cellGroup qs i j).length=9
  covered : GridCovered (cols qs i) (rows qs j) (Spacing.colour qs 1)
  size : (Spacing.colour qs 1).length = 19
  column : OneRepeat (qs.map Prod.fst) j
  row : OneRepeat (qs.map Prod.snd) i

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Board.mixed (h : Board qs) : MixedGrid qs 0 1 :=
  ⟨rfl,by have := h.group 0 1 (by decide) (by decide); omega,
    h.grid 0 1,h.size 1 (by decide),h.repeats.1,h.repeats.2⟩

theorem Pair.split (h : Board qs) (v : Pair qs 0 a b) :
    Split qs 0 1 a b ∧
    (((D qs a b).length=9 ∧ (S qs a b).length=9) ∨
     ((D qs a b).length=10 ∧ (S qs a b).length=10)) := by
  have sel := h.mixed
  have bounds := four_bounds v.hx.ax v.hy.ax (k:=1) rfl sel.size
    (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := bounds.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := bounds.sums
  have c : ((D qs a b).length=9 ∧ (S qs a b).length=9) ∨
      ((F qs a b).length=9 ∧ (G qs a b).length=9) := v.labels
  have r := v.x
  have u := v.y
  have x := v.u
  have y := v.v
  simp only [X,Y,R,U,axis,List.length_map] at r u x y
  have count : ((D qs a b).length=9 ∧ (S qs a b).length=9) ∨
      ((D qs a b).length=10 ∧ (S qs a b).length=10) := by omega
  exact ⟨⟨v.hx.ax,v.hy.ax,v.hx.small,v.hy.small,r.trans u.symm,x.trans y.symm,
    .inl ⟨r,x⟩,.inl ⟨r,count⟩,piece_cover sel.covered a b⟩,count⟩

private theorem axis_offset {ts : List Nat} {a : Nat} {p : Int}
    (len : (axis (piece ts a)).length = 10)
    (sym : Symmetric (sub (axis (piece ts a)) p)) :
    (p-a)%4 = 0 ∨ (p-a)%4 = 2 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < (axis (piece ts a)).length by omega)
  have h : x-p ∈ sub (axis (piece ts a)) p := List.mem_map_of_mem hx
  have he := residue (mem_sub.mp (sym _ h))
  have := residue hx
  omega

theorem mixed_ten {qs : List Cell} {i j a b : Nat} (sel : MixedGrid qs i j)
    (sp : Split qs i j a b) (hd : (D qs a b).length = 10) (hs : (S qs a b).length = 10) :
    ∃ p q, Ten qs i j a b p q := by
  obtain ⟨r,u,x,y⟩ := split_sizes sp (hd.trans hs.symm)
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    sel.size (by rw [sel.matching]; decide) sel.covered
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

theorem mixed_nine {qs : List Cell} {i j a b : Nat} (sel : MixedGrid qs i j)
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

theorem mixed_size (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) :
    (sub (F qs a b) (q-p)).length = 10 ∧ (sub (G qs a b) (q+p)).length = 10 := by
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    sel.size (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

theorem mixed_cover (sel : MixedGrid qs i j) (a b : Nat) (p q : Int) :
    Cover (sub (R qs i a) p) (sub (Y qs j b) q) (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
  translate_cover (axis_cover (piece_cover sel.covered a (b+2))) p q

theorem fixed_grid (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q)
    (xp : (sub (X qs i a) p).Perm (sub (D qs a b) (q-p)))
    (yp : (sub (Y qs j b) q).Perm (sub (D qs a b) (q-p)))
    (self : Cover (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p))
      (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p))) :
    (sub (X qs i a) p).Perm labels ∧ (sub (Y qs j b) q).Perm labels ∧
    (sub (D qs a b) (q-p)).Perm labels ∧
    (pos (sub (R qs i a) p) = Central.radii 2 ∨ pos (sub (R qs i a) p) = Central.radii 6) ∧
    Cover (sub (R qs i a) p) labels (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) := by
  have t := h.data
  have zero := residue (mem_sub.mp (xp.symm.subset t.centre))
  have par := h.parity
  have rw : ∀ x ∈ sub (R qs i a) p, x%4 = 2 := by
    intro x hx
    have := residue (mem_sub.mp hx)
    omega
  have rl : ∀ y ∈ sub (D qs a b) (q-p), y%4 = 0 := by
    intro y hy
    have e : (y+(q-p))%4 = ((b:Int)-a)%4 :=
      beq_iff_eq.mp (List.mem_filter.mp (mem_sub.mp hy)).2
    omega
  have nw := sub_nd t.xNodup p
  have sw := t.xSymm
  have lw : (sub (R qs i a) p).length = 10 := by rw [sub,List.length_map,t.xSize]
  have bw : ∀ x ∈ sub (R qs i a) p, x ≤ 37 := fun _ hx => (symmetric_bound sw _ hx).2
  have nl := sub_nd t.dNodup (q-p)
  have ll : (sub (D qs a b) (q-p)).length = 9 := by rw [sub,List.length_map,t.dSize]
  have square := h.complete.major
  have mixed : Cover (sub (R qs i a) p) (sub (D qs a b) (q-p))
      (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
    fun _ hx _ hy => Eq19.mixed_cover sel a b p q _ hx _ (yp.symm.subset hy)
  have budget : (sub (F qs a b) (q-p)).length + (sub (G qs a b) (q+p)).length ≤ 20 := by
    obtain ⟨u,v⟩ := mixed_size sel sp h
    omega
  have lp := labels_fixed nw sw lw bw rw nl t.symmetric ll rl t.centre self square mixed budget
  have square' : Cover (sub (R qs i a) p) (sub (R qs i a) p) labels labels :=
    fun _ hx _ hy => (square _ hx _ hy).imp (fun e => lp.subset e) (fun e => lp.subset e)
  have mixed' : Cover (sub (R qs i a) p) labels
      (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
    fun _ hx _ hy => mixed _ hx _ (lp.symm.subset hy)
  exact ⟨xp.trans lp,yp.trans lp,lp,short_axis nw sw lw bw rw square' mixed' budget,mixed'⟩

theorem usage_upper {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (xl : close (qs.map Prod.fst) i p ≤ 2) (yl : close (qs.map Prod.snd) j q ≤ 2) :
    inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p)) +
      (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤ 33 := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have sg : (Spacing.colour qs 1).Sublist qs := List.filter_sublist
  have xl' := Nat.le_trans (close_mono (sg.map Prod.fst) i p) xl
  have yl' := Nat.le_trans (close_mono (sg.map Prod.snd) j q) yl
  have used := usage (Spacing.colour qs 1) i j p q
  have group := colour_group qs i j
  rw [show (i+j)%2=1 by omega] at group
  rw [group,sel.matching,sel.size] at used
  have dp := split_inside ((Spacing.colour qs 1).map fun c => (c.2:Int)-c.1)
    ((b:Int)-a) ((↑(b+2 : Nat):Int)-a) (q-p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have ap := split_inside ((Spacing.colour qs 1).map fun c => (c.2:Int)+c.1)
    ((b:Int)+a) ((↑(b+2 : Nat):Int)+a) (q+p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  rw [dp,ap] at used
  change 9 + (inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p))) +
    (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤
    2*19 + close ((Spacing.colour qs 1).map Prod.fst) i p +
      close ((Spacing.colour qs 1).map Prod.snd) j q at used
  omega

theorem impossible {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : MixedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q)
    (xp : (sub (X qs i a) p).Perm labels) (yp : (sub (Y qs j b) q).Perm labels)
    (lp : (sub (D qs a b) (q-p)).Perm labels)
    (short : pos (sub (R qs i a) p) = Central.radii 2 ∨ pos (sub (R qs i a) p) = Central.radii 6)
    (mixed : Cover (sub (R qs i a) p) labels (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p))) :
    False := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have parity := h.parity
  have nx : (qs.map Prod.fst).Nodup ∨ OneRepeat (qs.map Prod.fst) j := by
    exact .inr sel.column
  have ny : (qs.map Prod.snd).Nodup ∨ OneRepeat (qs.map Prod.snd) i := .inr sel.row
  have xl := close_bound (a := a) (p := p) nx ij (by omega) h.data.xSymm short
    (fun _ m => m) xp.symm.subset
  have yl := close_bound (i := j) (a := b) (p := q) ny (by omega) (by omega)
    h.data.xSymm short h.agree.subset yp.symm.subset
  have used := usage_upper sel sp xl yl
  have d : inside (sub (D qs a b) (q-p)) = 9 :=
    (lp.filter Central.near).length_eq.trans (by decide)
  have s : inside (sub (S qs a b) (q+p)) = 9 :=
    ((h.data.agree.symm.trans lp).filter Central.near).length_eq.trans (by decide)
  have m := mixed_lower (sub_nd h.data.xNodup _) (by simp [sub,h.data.xSize])
    h.data.xSymm short mixed
  omega

theorem noncentral {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : MixedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q) :
    0 ∉ sub (X qs i a) p ∧ 0 ∉ sub (Y qs j b) q ∧
    ∃ v : List Int, v.Nodup ∧ Symmetric v ∧ v.length = 10 ∧
      Missing (sub (X qs i a) p) v ∧ Missing (sub (Y qs j b) q) v ∧
      Cover v v (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p)) := by
  rcases h.complete.minor with ⟨xp,yp,self⟩|minor
  · obtain ⟨x,y,l,short,mixed⟩ := fixed_grid sel sp h xp yp self
    exact (impossible sel sp h x y l short mixed).elim
  · exact minor

theorem nine_joint (sel : MixedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q) :
    ∃ v : List Int, Paired.Joint (sub (R qs i a) p) v (sub (D qs a b) (q-p)) ∧
      Missing (sub (X qs i a) p) v ∧ Missing (sub (Y qs j b) q) v := by
  have t := h.data
  obtain ⟨_,_,v,nv,sv,lv,mx,my,vv⟩ := noncentral sel sp h
  exact ⟨v,Large.joint t.xNodup nv (sub_nd t.dNodup _)
    t.xSymm sv t.symmetric t.xSize lv (by rw [sub,List.length_map,t.dSize])
    h.complete.major vv mx (h.parity.imp And.left And.left),mx,my⟩

theorem nine_mixed (sel : MixedGrid qs i j) (h : Nine qs i j a b p q)
    {v : List Int} (mx : Missing (sub (X qs i a) p) v) (my : Missing (sub (Y qs j b) q) v) :
    Mixed (sub (R qs i a) p) v (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) := by
  obtain ⟨m,pm⟩ := mx
  obtain ⟨n,pn⟩ := my
  refine .inr ⟨m,pm.symm.subset List.mem_cons_self,n,pn.symm.subset List.mem_cons_self,?_,?_⟩
  · have ty := pn.erase n
    simp only [List.erase_cons_head] at ty
    exact fun x hx y hy => Eq19.mixed_cover sel a b p q x hx y (ty.subset hy)
  · have tx := pm.erase m
    simp only [List.erase_cons_head] at tx
    have c : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) b)
      obtain ⟨_,_,e₁,e₂⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact fun x hx y hy => translate_cover c p q x (tx.subset hx) y (h.agree.subset hy)

theorem ten_mixed (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    Mixed (sub (R qs i a) p) (sub (U qs j b) q)
      (sub (D qs a b) (q-p)) (sub (S qs a b) (q+p)) ∧
    (sub (D qs a b) (q-p)).length + (sub (S qs a b) (q+p)).length ≤ 20 := by
  refine ⟨.inl (translate_cover (axis_cover sp.covered) p q),?_⟩
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    sel.size (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

theorem ten_remaining (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    ∃ ws vs ks, (ws,vs,ks) ∈ Paired.remaining ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs vs) ∧
      (sub (F qs a b) (q-p)).Perm (0 :: signs ks) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs ws) := by
  obtain ⟨m,bud⟩ := ten_mixed sel sp h
  obtain ⟨ws,vs,ks,t,r,u,l⟩ := h.joint.remaining_cases m bud
  obtain ⟨x,px⟩ := h.complete.xMiss
  obtain ⟨y,py⟩ := h.complete.yMiss
  exact ⟨ws,vs,ks,t,r,u,l,⟨x,u.symm.trans px⟩,⟨y,r.symm.trans py⟩⟩

theorem nine_remaining (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) :
    ∃ ws vs ks, (ws,vs,ks) ∈ Paired.remaining ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs ws) ∧
      (sub (D qs a b) (q-p)).Perm (0 :: signs ks) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs vs) := by
  obtain ⟨v,t,mx,my⟩ := nine_joint sel sp h
  obtain ⟨lf,lg⟩ := mixed_size sel sp h
  obtain ⟨ws,vs,ks,row,r,u,l⟩ := t.remaining_cases (nine_mixed sel h mx my) (by omega)
  obtain ⟨x,px⟩ := mx
  obtain ⟨y,py⟩ := my
  exact ⟨ws,vs,ks,row,r,h.agree.symm.trans r,l,⟨x,u.symm.trans px⟩,⟨y,u.symm.trans py⟩⟩


open Queen75.Spacing (score nr res)
open Queen75.Large.Paired (Partial alternatives)
variable {ws vs : List Nat}

private theorem split_nr (l : List Int) (r s p : Int)
    (rs : s%4=(r+2)%4) (par : ∀ x ∈ l, x%2 = r%2) :
    nr 0 (sub l p) = nr 0 (sub (pick l r) p) + nr 0 (sub (pick l s) p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have pe := par x List.mem_cons_self
    have h := ih (fun y hy => par y (List.mem_cons_of_mem _ hy))
    simp only [nr,res,sub,Four.pick,List.filter_cons,List.map_cons,beq_iff_eq] at h ⊢
    have e : x%4=r%4 ∧ x%4≠s%4 ∨ x%4≠r%4 ∧ x%4=s%4 := by omega
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · simp only [if_pos a,if_neg b,List.map_cons,List.filter_cons,beq_iff_eq]
      split <;> (try simp only [List.length_cons]) <;> omega
    · simp only [if_neg a,if_pos b,List.map_cons,List.filter_cons,beq_iff_eq]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem score_split (sel : MixedGrid qs i j) (sp : Split qs i j a b) (p q : Int) :
    score qs 1 p q =
      nr 0 (sub (D qs a b) (q-p)) + nr 0 (sub (F qs a b) (q-p)) +
      (nr 0 (sub (S qs a b) (q+p)) + nr 0 (sub (G qs a b) (q+p))) := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  let cs := Spacing.colour qs 1
  have dp := split_nr (cs.map fun c => (c.2:Int)-c.1)
    ((b:Int)-a) ((↑(b+2 : Nat):Int)-a) (q-p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have ap := split_nr (cs.map fun c => (c.2:Int)+c.1)
    ((b:Int)+a) ((↑(b+2 : Nat):Int)+a) (q+p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have d : Spacing.D (cs.map (Spacing.move p q)) =
      sub (cs.map fun c => (c.2:Int)-c.1) (q-p) := by
    simp only [Spacing.D,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  have s : Spacing.S (cs.map (Spacing.move p q)) =
      sub (cs.map fun c => (c.2:Int)+c.1) (q+p) := by
    simp only [Spacing.S,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  change nr 0 (Spacing.D (cs.map (Spacing.move p q))) +
    nr 0 (Spacing.S (cs.map (Spacing.move p q))) = _
  rw [d,s,dp,ap]
  rfl

private theorem nr_nine {l : List Int} (p : l.Perm (0 :: signs [12,24,36,48])) : nr 0 l = 9 :=
  (p.filter (fun z => z%3 == 0)).length_eq.trans (by decide)

theorem nine_partial (sel : MixedGrid qs i j) (a b : Nat) (p q : Int)
    (pw : (sub (R qs i a) p).Perm (signs ws)) (pu : (sub (U qs j b) q).Perm (signs ws))
    (mx : Missing (sub (X qs i a) p) (signs vs)) (my : Missing (sub (Y qs j b) q) (signs vs)) :
    ∃ g h, Partial (signs ws) (signs vs) (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) g h := by
  obtain ⟨g,pg⟩ := mx
  obtain ⟨h,ph⟩ := my
  refine ⟨g,h,?_,?_⟩
  · intro x hx y hy
    rcases List.mem_cons.mp (ph.subset hy) with e|m
    · exact .inl e
    · exact .inr (Eq19.mixed_cover sel a b p q x (pw.symm.subset hx) y m)
  · intro x hx y hy
    rcases List.mem_cons.mp (pg.subset hx) with e|m
    · exact .inl e
    have c : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) b)
      obtain ⟨_,_,e₁,e₂⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact .inr (.inr (translate_cover c p q x m y (pu.symm.subset hy)))

theorem ten_partial (sel : MixedGrid qs i j) (sp : Split qs i j a b) (p q : Int)
    (pw : (sub (R qs i a) p).Perm (signs ws)) (pu : (sub (U qs j b) q).Perm (signs vs))
    (mx : Missing (sub (X qs i a) p) (signs vs)) (my : Missing (sub (Y qs j b) q) (signs ws)) :
    ∃ g h, Partial (signs ws) (signs vs) (sub (D qs a b) (q-p)) (sub (S qs a b) (q+p)) g h := by
  obtain ⟨g,pg⟩ := mx
  obtain ⟨h,ph⟩ := my
  refine ⟨g,h,?_,?_⟩
  · intro x hx y hy
    exact .inr (translate_cover (axis_cover sp.covered) p q x (pw.symm.subset hx) y (pu.symm.subset hy))
  · intro x hx y hy
    rcases List.mem_cons.mp (pg.subset hx) with e|m
    · exact .inl e
    rcases List.mem_cons.mp (ph.subset hy) with e|n
    · exact .inr (.inl e)
    have c : Cover (X qs i a) (Y qs j b) (D qs a b) (S qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) (b+2))
      obtain ⟨e₁,e₂,_,_⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact .inr (.inr (translate_cover c p q x m y n))

theorem ten_size (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    (sub (D qs a b) (q-p)).length = 10 ∧ (sub (S qs a b) (q+p)).length = 10 := by
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    sel.size (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

open Queen75.Large.Paired (Compact compact_close compact_impossible odd_span)
private theorem tight_usage {rs us xs ys : List Nat}
    (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (pi : (p-a)%4=0 ∨ (p-a)%4=2) (qj : (q-b)%4=0 ∨ (q-b)%4=2)
    (cx : Compact rs xs) (cy : Compact us ys)
    (pr : (sub (R qs i a) p).Perm (signs rs)) (pu : (sub (U qs j b) q).Perm (signs us))
    (mx : Missing (sub (X qs i a) p) (signs xs)) (my : Missing (sub (Y qs j b) q) (signs ys)) :
    inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p)) +
      (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤ 33 := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have nx : (qs.map Prod.fst).Nodup ∨ OneRepeat (qs.map Prod.fst) j := by
    exact .inr sel.column
  have ny : (qs.map Prod.snd).Nodup ∨ OneRepeat (qs.map Prod.snd) i := .inr sel.row
  have xl := compact_close (a := a) (p := p) nx ij (by omega) cx pr mx
  have yl := compact_close (i := j) (a := b) (p := q) ny (by omega) (by omega) cy pu my
  exact usage_upper sel sp xl yl

theorem regular_nine (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q)
    (r : (sub (R qs i a) p).Perm (signs ws)) (u : (sub (U qs j b) q).Perm (signs ws))
    (l : (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (x : Missing (sub (X qs i a) p) (signs vs)) (y : Missing (sub (Y qs j b) q) (signs vs)) :
    ¬ Compact ws vs ∧ ¬(ws=[20,24,28,32,36] ∧ vs=[22,26,30,34,38]) := by
  constructor
  · intro c
    have := h.parity
    have upper := tight_usage sel sp (by omega) (by omega) c c r u x y
    exact compact_impossible c (nine_mixed sel h x y) r (.refl _) l h.data.agree (by omega)
  · rintro ⟨rfl,rfl⟩
    have := sel.opposite
    rcases (show i=1 ∨ j=1 by omega) with a|b
    · exact odd_span a r x
    · exact odd_span b u y

theorem regular_ten (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q)
    (r : (sub (R qs i a) p).Perm (signs ws)) (u : (sub (U qs j b) q).Perm (signs vs))
    (l : (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (x : Missing (sub (X qs i a) p) (signs vs)) (y : Missing (sub (Y qs j b) q) (signs ws)) :
    ¬ Compact ws vs ∧ ¬(ws=[20,24,28,32,36] ∧ vs=[22,26,30,34,38]) := by
  constructor
  · intro c
    have := h.parity
    have upper := tight_usage sel sp (by omega) (by omega) c c.flip r u x y
    exact compact_impossible c (ten_mixed sel sp h).1 r u l h.data.agree (by omega)
  · rintro ⟨_,rfl⟩
    have := symmetric_bound h.data.ySymm 38 (u.symm.subset (by decide))
    omega

theorem ten_dense (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.reg ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs vs) ∧
      (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs ws) := by
  obtain ⟨ws,vs,ks,row,r,u,l,mx,my⟩ := ten_remaining sel sp h
  rcases alternatives row with ⟨t,rfl⟩|⟨rfl,sparse⟩
  · exact ⟨ws,vs,Paired.in_reg t (regular_ten sel sp h r u l mx my),r,u,l,mx,my⟩
  obtain ⟨g,n,c⟩ := ten_partial sel sp p q r u mx my
  obtain ⟨dl,sl⟩ := ten_size sel sp h
  have := c.concentration sparse dl sl
  have := nr_nine l
  have := nr_nine (h.data.agree.symm.trans l)
  rw [Eq19.score_split sel sp p q] at cap
  omega

theorem nine_dense (sel : MixedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.reg ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs ws) ∧
      (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs vs) := by
  obtain ⟨ws,vs,ks,row,r,u,l,mx,my⟩ := nine_remaining sel sp h
  rcases alternatives row with ⟨t,rfl⟩|⟨rfl,sparse⟩
  · exact ⟨ws,vs,Paired.in_reg t (regular_nine sel sp h r u l mx my),r,u,l,mx,my⟩
  obtain ⟨g,n,c⟩ := nine_partial sel a b p q r u mx my
  obtain ⟨dl,sl⟩ := mixed_size sel sp h
  have := c.concentration sparse dl sl
  have := nr_nine l
  have := nr_nine (h.data.agree.symm.trans l)
  rw [Eq19.score_split sel sp p q] at cap
  omega

/-- The order of the two positive halves is determined by the first
column class. The second class omits an entry of the same half. -/
def template (w v : List Nat) := signs w ++ signs v

private theorem append_sum (xs ys : List Int) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons z xs ih => simp [ih,Int.add_assoc]

private theorem signs_zero (l : List Nat) : (signs l).sum = 0 := by
  have h : (l.map (fun z : Nat => -(z:Int))).sum =
      -(l.map (fun z : Nat => (z:Int))).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [signs,append_sum,h]
  change (l.map (fun z : Nat => (z:Int))).sum + -(l.map (fun z : Nat => (z:Int))).sum = 0
  omega

theorem Pair.identify (h : Board qs) (v : Pair qs 0 a b)
    (hp : 10*p = (R qs 0 a).sum) (hq : 10*q = (U qs 1 b).sum)
    {d : Int} (hd : (xAxis qs 0 p).sum = -d) :
    ∃ w t k, (w,t,k) ∈ Paired.reg ∧ d ∈ signs t ∧
      (d::xAxis qs 0 p).Perm (template w t) := by
  have sel := h.mixed
  obtain ⟨sp,counts⟩ := v.split h
  have build (w t : List Nat) (r : (sub (R qs 0 a) p).Perm (signs w))
      (x : Missing (sub (X qs 0 a) p) (signs t)) :
      d ∈ signs t ∧ (d::xAxis qs 0 p).Perm (template w t) := by
    obtain ⟨z,hz⟩ := x
    have xx : (xAxis qs 0 p).Perm (sub (R qs 0 a) p ++ sub (X qs 0 a) p) :=
      halves _ _ _ sp.ax _
    have match' : (z::xAxis qs 0 p).Perm (template w t) :=
      (xx.cons _).trans (List.perm_middle.symm.trans (r.append hz.symm))
    have sum := Even.perm_sum match'
    rw [List.sum_cons,hd,template,append_sum,signs_zero,signs_zero] at sum
    have : z=d := by omega
    subst z
    exact ⟨hz.symm.subset List.mem_cons_self,match'⟩
  rcases counts with ⟨ld,ls⟩|⟨ld,ls⟩
  · obtain ⟨p',q',c⟩ := mixed_nine sel sp ld ls
    have := c.data.xMean
    have := c.data.yMean
    have ep : p'=p := by omega
    have eq : q'=q := by omega
    subst p' q'
    obtain ⟨w,t,row,r,_,_,x,_⟩ := nine_dense sel sp c (h.no_three p q)
    exact ⟨w,t,[4,8,12,16],row,build w t r x⟩
  · obtain ⟨p',q',c⟩ := mixed_ten sel sp ld ls
    have := c.data.xMean
    have := c.data.yMean
    have ep : p'=p := by omega
    have eq : q'=q := by omega
    subst p' q'
    obtain ⟨w,t,row,r,_,_,x,_⟩ := ten_dense sel sp c (h.no_three p q)
    exact ⟨w,t,[4,8,12,16],row,build w t r x⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated :
    ∀ t ∈ Paired.reg, ∀ x ∈ signs t.1, ∀ y ∈ signs t.2.1, x%4 ≠ y%4 := by
  decide +kernel

structure Shape (qs : List Cell) (p₀ p₁ q d₀ d₁ e : Int) (w v k : List Nat) : Prop where
  common : Common qs p₀ p₁ q d₀ d₁ e
  row : (w,v,k) ∈ Paired.reg
  x₀ : (d₀::xAxis qs 0 p₀).Perm (template w v)
  x₁ : (d₁::xAxis qs 1 p₁).Perm (template w v)
  y : (e::yAxis qs 1 q).Perm (template w v)
  first : d₀ ∈ signs v
  second : d₁ ∈ signs v

/-- One ordered triple controls three parity classes at once. -/
theorem Board.shapes (h : Board qs) :
    ∃ p₀ p₁ q d₀ d₁ e w v k, Shape qs p₀ p₁ q d₀ d₁ e w v k := by
  obtain ⟨a₀,x₀⟩ := major (qs.map Prod.fst) 0 (by decide)
  obtain ⟨a₁,x₁⟩ := major (qs.map Prod.fst) 1 (by decide)
  obtain ⟨b,y⟩ := major (qs.map Prod.snd) 1 (by decide)
  have m := h.pair x₀ y
  obtain ⟨p₀,q,d₀,e,hp,hq,h₀,hy,m₀,g₀⟩ := Pair.matched h m
  obtain ⟨p₁,q',d₁,e',_,hq',h₁,_,m₁,g₁⟩ := Pair.matched h (h.pair x₁ y)
  have eq : q'=q := by omega
  subst q'
  have := g₀.sums.2
  have := g₁.sums.2
  have eq : e'=e := by omega
  subst e'
  have c : Common qs p₀ p₁ q d₀ d₁ e := ⟨⟨h₀,h₁,hy⟩,⟨m₀,m₁⟩,g₀,g₁⟩
  obtain ⟨w,v,k,r,f,tx⟩ := m.identify h hp hq g₀.sums.1
  have ty := g₀.equal.symm.trans tx
  have tz := g₁.equal.trans ty
  refine ⟨p₀,p₁,q,d₀,d₁,e,w,v,k,c,r,tx,tz,ty,f,?_⟩
  have m' : d₁ ∈ signs w ++ signs v := tz.subset List.mem_cons_self
  exact (List.mem_append.mp m').resolve_left fun mem =>
    separated (w,v,k) r d₁ mem d₀ f (c.same_residue h).symm

end Queen75.Eq19
