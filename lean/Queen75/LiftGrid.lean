import Queen75.LiftParity

/-!
# The four parity products in II.9

Both column classes use the board centre. The reflection on the larger
class supplies the common labels of each colour. Their first moments
account for the queen rows, and their second moments account for both
queen coordinates.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Imbalance
open Queen75.ZI (Cover)
open Queen75.Even (sq)

structure Grid (Z W Y R H J : List Int) : Prop where
  lz : Z.length = 20
  lw : W.length = 18
  ly : Y.length = 19
  lr : R.length = 19
  lh : H.length = 19
  lj : J.length = 19
  nz : Z.Nodup
  nw : W.Nodup
  ny : Y.Nodup
  nr : R.Nodup
  nh : H.Nodup
  nj : J.Nodup
  sz : Symmetric Z
  sw : Symmetric W
  zz0 : 0 ∉ Z
  ww0 : 0 ∉ W
  pz : ∀ z ∈ Z, z%2 = 0
  pw : ∀ w ∈ W, w%2 = 1
  py : ∀ y ∈ Y, y%2 = 0
  pr : ∀ r ∈ R, r%2 = 1
  ph : ∀ h ∈ H, h%2 = 0
  pj : ∀ u ∈ J, u%2 = 1
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  bw : ∀ w ∈ W, -37 ≤ w ∧ w ≤ 37
  by' : ∀ y ∈ Y, -37 ≤ y ∧ y ≤ 37
  br : ∀ r ∈ R, -37 ≤ r ∧ r ≤ 37
  bh : ∀ h ∈ H, -74 ≤ h ∧ h ≤ 74
  bj : ∀ u ∈ J, -74 ≤ u ∧ u ≤ 74
  zy : Cover Z Y H H
  zr : Cover Z R J J
  wy : Cover W Y J J
  wr : Cover W R H H
  sumZ : Z.sum = 0
  sumW : W.sum = 0
  energy : ∃ r : Int, Y.sum + R.sum + H.sum + J.sum = r ∧
    sq Z + sq W + sq Y + sq R + sq H + sq J = 70300 + r*r ∧ -37 ≤ r ∧ r ≤ 37

variable {qs : List Cell}

private theorem sizes (d : Fixed qs) : (X qs 0 0).length = 20 ∧ (X qs 0 1).length = 18 := by
  have e : (X qs 0 0).length = vc qs 1 := by
    have p : (X qs 0 0).Perm ((cols qs).filter fun x => (x+0)%2 == 0) :=
      d.base.perm_cols.filter _
    rw [p.length_eq,cols,axis,List.filter_map,List.length_map,vc,byParity]
    congr 2
    funext n
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,id_eq,beq_iff_eq]
    omega
  have l := (splitX qs 0).length_eq
  rw [List.length_append,d.base.fixed.2.1] at l
  rw [d.parity.2.1] at e
  omega

private theorem ndX (qs : List Cell) (i : Int) : (X qs 0 i).Nodup :=
  (show (E qs 0).Nodup from nd_distinct _).sublist List.filter_sublist

private theorem label_nd (d : Fixed qs) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    (pieceL qs 0 i).Nodup := by
  have x := (sizes d).1
  have y := d.base.row_size i hi
  have l := d.base.label_size i hi
  have c := d.base.product_cover 0 i
  rw [show ((0:Int)+i)%2=i by omega] at c
  have cc : Cover (X qs 0 0) (pieceY qs i) (distinct (pieceL qs 0 i))
      (distinct (pieceL qs 0 i)) :=
    fun x hx y hy => (c x hx y hy).imp mem_distinct.mpr mem_distinct.mpr
  have := Spacing.two_directions (ndX qs 0) (pieceY_nd qs i) (by omega) (by omega) cc
  exact nd_min (by omega)

private theorem x_bound (d : Fixed qs) (i : Int) (x : Int) (hx : x ∈ X qs 0 i) :
    -37 ≤ x ∧ x ≤ 37 := by
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (d.base.perm_cols.subset (List.mem_filter.mp hx).1)
  have := (vacant_mem.mp hn).1
  omega

private theorem label_bound (d : Fixed qs) (i : Int) (u : Int) (hu : u ∈ pieceL qs 0 i) :
    -74 ≤ u ∧ u ≤ 74 ∧ u%2 = i := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
  obtain ⟨mem,hp⟩ := List.mem_filter.mp hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  have := beq_iff_eq.mp hp
  obtain ⟨cx,cy⟩ := d.base.ok.2 q hq
  omega

private theorem moments (d : Fixed qs) :
    ∃ r : Int, (pieceY qs 0).sum + (pieceY qs 1).sum +
      (pieceL qs 0 0).sum + (pieceL qs 0 1).sum = r ∧
    sq (X qs 0 0) + sq (X qs 0 1) + sq (pieceY qs 0) + sq (pieceY qs 1) +
      sq (pieceL qs 0 0) + sq (pieceL qs 0 1) = 70300 + r*r ∧ -37 ≤ r ∧ r ≤ 37 := by
  obtain ⟨rs,_,bound,len,s,e⟩ := Full.accounting (ts := qs.map Prod.snd) (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (d.base.ok.2 q hq).2)
  rw [d.base.sizeY,List.length_map,d.base.len] at len
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp (show rs.length = 1 by omega)
  change (qY qs).sum + (rows qs).sum = [r].sum at s
  change sq (qY qs) + sq (rows qs) = 35150 + sq [r] at e
  rw [List.sum_cons,List.sum_nil,Int.add_zero] at s
  rw [show sq [r] = r*r by simp [sq]] at e
  have ex := (perm_moments ((splitX qs 0).trans d.base.perm_cols)).2
  obtain ⟨sy,ey⟩ := perm_moments (splitY qs)
  obtain ⟨sl,el⟩ := perm_moments (splitL qs 0)
  obtain ⟨sum,labels⟩ := d.base.label_energy
  have := d.ex
  exact ⟨r,by omega,by omega,bound r List.mem_cons_self⟩

theorem Fixed.grid (d : Fixed qs) : ∃ Z W Y R H J : List Int, Grid Z W Y R H J := by
  obtain ⟨lz,lw⟩ := sizes d
  have zero (i : Int) : (X qs 0 i).sum = 0 := by
    simpa using Full.odd_sum (ndX qs i) (symmetricX qs 0 i) id (fun _ => rfl)
  refine ⟨X qs 0 0, X qs 0 1, pieceY qs 0, pieceY qs 1, pieceL qs 0 0, pieceL qs 0 1,
    lz,lw,d.base.row_size 0 (by decide),d.base.row_size 1 (by decide),
    d.base.label_size 0 (by decide),d.base.label_size 1 (by decide),
    ndX _ _,ndX _ _,pieceY_nd _ _,pieceY_nd _ _,label_nd d _ (by decide),label_nd d _ (by decide),
    symmetricX _ _ _,symmetricX _ _ _,symmetric_no_zero (ndX _ _) (symmetricX _ _ _) (by rw [lz]),
    symmetric_no_zero (ndX _ _) (symmetricX _ _ _) (by rw [lw]),?_,?_,?_,?_,?_,?_,
    x_bound d 0,x_bound d 1,row_bounds qs,?_,?_,?_,
    d.base.product_cover 0 0,d.base.product_cover 0 1,d.base.product_cover 1 0,
    d.base.product_cover 1 1,zero 0,zero 1,moments d⟩
  · intro x hx; have := beq_iff_eq.mp (List.mem_filter.mp hx).2; omega
  · intro x hx; have := beq_iff_eq.mp (List.mem_filter.mp hx).2; omega
  · exact fun _ hy => (pieceY_range hy).2.2
  · exact fun _ hy => (pieceY_range hy).2.2
  · exact fun _ hu => (label_bound d _ _ hu).2.2
  · exact fun _ hu => (label_bound d _ _ hu).2.2
  · exact fun _ hy => ⟨(pieceY_range hy).1,(pieceY_range hy).2.1⟩
  · exact fun _ hu => ⟨(label_bound d _ _ hu).1,(label_bound d _ _ hu).2.1⟩
  · exact fun _ hu => ⟨(label_bound d _ _ hu).1,(label_bound d _ _ hu).2.1⟩

theorem Grid.bz36 {Z W Y R H J : List Int} (g : Grid Z W Y R H J) :
    ∀ z ∈ Z, -36 ≤ z ∧ z ≤ 36 := by
  intro z hz
  have := g.pz z hz
  have := g.bz z hz
  omega

end Queen75.Lift
