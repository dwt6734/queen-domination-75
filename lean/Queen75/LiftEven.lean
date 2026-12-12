import Queen75.LiftExclude

/-!
# The fixed column classes of II.9

The enlarged and actual column sets both have size 38. Thus each
parity class is already symmetric about zero. Counting the occurrences
of occupied columns as a multiset locates the sole repetition at zero.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Even Queen75.Imbalance

structure Fixed (qs : List Cell) : Prop where
  base : Base qs 0
  actual : (cols qs).length = 38
  sym : Symmetric (cols qs)
  repeatAt : (qX qs).Perm (0 :: axis ((List.range 75).filter (qs.map Prod.fst).contains))
  ex : sq (qX qs) + sq (cols qs) = 35150
  sx : (qX qs).sum = 0
  sy : (cols qs).sum = 0
  classSym : ∀ i : Nat, i ≤ 1 → Symmetric (BoardReflection.coords (BoardReflection.columns qs i) 0)
  classMean : ∀ k : Nat, k ≤ 1 → (qX (Spacing.colour qs k)).sum = 0

variable {qs : List Cell}

private theorem class_sym (s : Symmetric (cols qs)) (i : Nat) :
    Symmetric (BoardReflection.coords (BoardReflection.columns qs i) 0) := by
  intro z hz
  obtain ⟨n,hn,e⟩ := List.mem_map.mp hz
  obtain ⟨hv,hp⟩ := List.mem_filter.mp hn
  have pe : n%2 = i := beq_iff_eq.mp hp
  have hm : (n:Int)-37 ∈ cols qs := List.mem_map.mpr ⟨n,hv,rfl⟩
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp (s _ hm)
  unfold Spacing.shift at e
  have pk : k%2=i := by omega
  exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hk,beq_iff_eq.mpr pk⟩,
    by unfold Spacing.shift; omega⟩

/-- There is no room for any new reflected column. -/
theorem Base.perm_cols (d : Base qs 0) : (E qs 0).Perm (cols qs) := by
  have sub : cols qs ⊆ E qs 0 := by
    intro z hz
    exact mem_mirror.mpr (.inl (List.mem_map.mpr ⟨z,hz,by omega⟩))
  obtain ⟨v,p⟩ := extraction _ _ (cols_nd qs) sub
  have len := p.length_eq
  rw [List.length_append,d.fixed.2.1,d.fixed.2.2] at len
  rwa [List.eq_nil_of_length_eq_zero (show v.length=0 by omega),List.append_nil] at p

private theorem repeat_zero (d : Base qs 0) (sx : (qX qs).sum=0) (sy : (cols qs).sum=0) :
    (qX qs).Perm (0 :: axis ((List.range 75).filter (qs.map Prod.fst).contains)) ∧
    sq (qX qs) + sq (cols qs) = 35150 := by
  let os := axis ((List.range 75).filter (qs.map Prod.fst).contains)
  have nd : os.Nodup := axis_nd (List.nodup_range.sublist List.filter_sublist)
  have sub : os ⊆ qX qs := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  have part : (os ++ cols qs).Perm (axis (List.range 75)) := by
    unfold os cols axis
    rw [← List.map_append]
    exact (List.filter_append_perm _ _).map _
  obtain ⟨r,ext⟩ := extraction _ _ nd sub
  have ln := part.length_eq
  rw [List.length_append,d.fixed.2.2,axis,List.length_map,List.length_range] at ln
  have lr := ext.length_eq
  rw [List.length_append,qX,axis,List.length_map,List.length_map,d.len] at lr
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show r.length=1 by omega)
  have p : (qX qs).Perm (z::os) := ext.trans List.perm_append_comm
  have whole : (qX qs ++ cols qs).Perm (z :: axis (List.range 75)) :=
    (p.append_right _).trans (.cons _ part)
  obtain ⟨sum,energy⟩ := perm_moments whole
  rw [sx,sy,List.sum_cons,show (axis (List.range 75)).sum=0 by decide +kernel] at sum
  have zero : z=0 := by omega
  subst z
  exact ⟨p,energy.trans (show sq (0 :: axis (List.range 75)) = 35150 by decide +kernel)⟩

theorem fixed_board (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (x20 : vc qs 0=20 ∨ vc qs 1=20) : Fixed qs := by
  obtain ⟨t,d⟩ := lift_any ok dom hk bal r0 r1 x20
  obtain ⟨rfl,_,actual⟩ := d.fixed
  have s : Symmetric (cols qs) := fun x hx =>
    d.perm_cols.subset (mirror_symm _ x (d.perm_cols.symm.subset hx))
  have sx : (qX qs).sum = 0 := by simpa using d.qsum
  have sy : (cols qs).sum = 0 := by
    simpa using Full.odd_sum (cols_nd qs) s id (fun _ => rfl)
  obtain ⟨p,e⟩ := repeat_zero d sx sy
  exact ⟨d,actual,s,p,e,sx,sy,fun i _ => class_sym s i,fun k a => by simpa using d.classMean k a⟩

end Queen75.Lift
