import Queen75.FullSymmetry

/-!
# A row adjoined by reflection

Thirty-seven vacancies leave exactly one occurrence of each occupied
row. A reflected extension by one row therefore fixes the value of
that row from the sum of the queen coordinates and the centre of
reflection. No bound is imposed on the added coordinate.
-/
namespace Queen75.Full
variable {qs : List Cell} {ys : List Int} {b : Int}

private theorem sum_reflected (xs : List Int) (h : Int) :
    (xs.map (fun y => h-y)).sum = (xs.length:Int)*h - xs.sum := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,List.sum_cons,ih,Int.ofNat_succ,
      Int.add_mul,Int.one_mul]
    omega

theorem sum_centre (nd : ys.Nodup) (len : ys.length=38)
    (sym : ∀ y∈ys, 2*b-y∈ys) : ys.sum = 38*b := by
  have sub : ys ⊆ ys.map (fun y => 2*b-y) :=
    fun y hy => List.mem_map.mpr ⟨_,sym y hy,by omega⟩
  obtain ⟨r,hr⟩ := Even.extraction _ _ nd sub
  have hl := hr.length_eq
  rw [List.length_map,List.length_append] at hl
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at hr
  have s := Even.perm_sum hr
  rw [sum_reflected,len] at s
  omega

private theorem added_row (ok : Legal 75 qs) (hl : qs.length=38)
    (ny : (rows qs).length=37) (qb : (qY qs).sum=38*b) (sub : rows qs ⊆ ys)
    (nd : ys.Nodup) (len : ys.length=38) (sym : ∀ y∈ys, 2*b-y∈ys) :
    ys.Perm ((76*b)::rows qs) := by
  obtain ⟨r,_,_,lr,sr,_⟩ := accounting (ts := qs.map Prod.snd) (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (ok.2 _ hq).2)
  have sz := ny
  rw [rows,axis,List.length_map] at sz
  rw [List.length_map] at lr
  change (qY qs).sum + (rows qs).sum = r.sum at sr
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.sum_nil,qb] at sr
  obtain ⟨l,perm⟩ := Even.extraction _ _ (rows_nd qs) sub
  have lp := perm.length_eq
  rw [List.length_append] at lp
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
  have hp : ys.Perm (a::rows qs) := perm.trans List.perm_append_comm
  have h := Even.perm_sum hp
  rw [sum_centre nd len sym,List.sum_cons] at h
  rw [show 76*b=a by omega]
  exact hp

/-- The reflected partner of the additional row is either the row
itself or a genuine vacancy in the interval from -37 to 37. -/
theorem virtual_sum (ok : Legal 75 qs) (hl : qs.length=38)
    (ny : (rows qs).length=37) (qb : (qY qs).sum=38*b) (sub : rows qs ⊆ ys)
    (nd : ys.Nodup) (len : ys.length=38) (sym : ∀ y∈ys, 2*b-y∈ys) :
    b=0 ∧ ys.sum=0 := by
  have p := added_row ok hl ny qb sub nd len sym
  have ha : 76*b ∈ ys := p.symm.subset List.mem_cons_self
  have s := sum_centre nd len sym
  rcases List.mem_cons.mp (p.subset (sym _ ha)) with e|m
  · omega
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp m
    have := (vacant_mem.mp hi).1
    omega

/-- The added row would be the centre itself, impossible in a symmetric
set of 38 distinct coordinates. -/
theorem virtual_impossible (ok : Legal 75 qs) (hl : qs.length=38)
    (ny : (rows qs).length=37) (qb : (qY qs).sum=38*b) (sub : rows qs ⊆ ys)
    (nd : ys.Nodup) (len : ys.length=38) (sym : ∀ y∈ys, 2*b-y∈ys) :
    False := by
  have p := added_row ok hl ny qb sub nd len sym
  have ha : 76*b ∈ ys := p.symm.subset List.mem_cons_self
  have e := (virtual_sum ok hl ny qb sub nd len sym).1
  rw [e,Int.mul_zero] at ha
  simp only [e,Int.mul_zero,Int.zero_sub] at sym
  exact Imbalance.symmetric_no_zero nd sym (by rw [len]) ha

theorem virtual_column_mean (hl : qs.length=38) (nx : (cols qs).length=40)
    (nd : ys.Nodup) (len : ys.length=38)
    (cov : ZI.Cover (cols qs) ys (diff qs) (plus qs)) :
    ∃ h : Int, (cols qs).sum = 20*h := by
  have ld : (diff qs).length=38 := by simp [diff,hl]
  have ls : (plus qs).length=38 := by simp [plus,hl]
  obtain ⟨h,hx,_,_⟩ := ZI.reflect (cols_nd qs) nd cov (by omega)
    (by rw [ld,nx,len]; unfold ZI.Width; decide)
  rw [nx] at hx
  exact ⟨h,by omega⟩

end Queen75.Full
