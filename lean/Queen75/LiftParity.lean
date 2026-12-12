import Queen75.LiftEven

/-!
# The fixed case with one repeated line on each axis

The board indices 0 through 74 have the opposite parity to the centred
coordinates. Thus the cell group (0,0) consists of queens on odd
centred columns and odd centred rows. Both colours have zero column
sum. Their odd-column counts are even, fixing all four group sizes.
-/
namespace Queen75.Lift
open Queen75.Full
variable {qs : List Cell}

/-- Counts in the original board indices, before subtracting 37. -/
theorem Fixed.parity (d : Fixed qs) :
    vc qs 0 = 18 ∧ vc qs 1 = 20 ∧
    (cellGroup qs 0 0).length = 10 ∧ (cellGroup qs 0 1).length = 10 ∧
    (cellGroup qs 1 0).length = 9 ∧ (cellGroup qs 1 1).length = 9 := by
  have c0 := d.classMean 0 (by decide)
  have c1 := d.classMean 1 (by decide)
  rw [qX_sum,Spacing.colour,d.base.bal.1] at c0
  rw [qX_sum,Spacing.colour,d.base.bal.2.1] at c1
  obtain ⟨p,_,q,_⟩ := group_sum_mod qs
  unfold Interp.U at c0 c1
  have h := d.actual
  rw [cols,axis,List.length_map] at h
  have sz : vc qs 0 + vc qs 1 = 38 := (parity_lengths id _).trans h
  obtain ⟨l0,l1⟩ := group_lengths qs
  rw [d.base.bal.1] at l0
  rw [d.base.bal.2.1] at l1
  have := d.base.x20
  obtain ⟨x0,x1,y0,y1⟩ := occupancy_bounds qs
  rw [d.base.r0] at y0
  rw [d.base.r1] at y1
  have even00 : (cellGroup qs 0 0).length % 2 = 0 := by omega
  have even01 : (cellGroup qs 0 1).length % 2 = 0 := by omega
  have eq : (cellGroup qs 0 0).length = (cellGroup qs 0 1).length := by omega
  omega

/-- Both 20 by 19 products use the same twenty centred even columns
and have reflection parameter zero. -/
theorem Fixed.rectangle (d : Fixed qs) (j : Nat) (hj : j ≤ 1) :
    BoardReflection.Axis (BoardReflection.columns qs 1) (BoardReflection.rows qs j)
      (BoardReflection.groupAt qs 1 j) 0 := by
  have r : vr qs j=19 := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact d.base.r0
    · exact d.base.r1
  obtain ⟨a,ax,_⟩ := BoardReflection.board_columns d.base.dom d.base.bal
    d.parity.2.1 (Nat.le_of_eq r.symm)
  have e := d.classMean ((1+j)%2) (by omega)
  change (qX (BoardReflection.groupAt qs 1 j)).sum = 0 at e
  rw [qX_sum,ax.num,ax.queenMean] at e
  rwa [show 0=a by omega]

theorem Fixed.columns_even (d : Fixed qs) :
    let zs := BoardReflection.coords (BoardReflection.columns qs 1) 0
    zs.length=20 ∧ zs.Nodup ∧ Imbalance.Symmetric zs ∧ 0 ∉ zs ∧
      ∀ z ∈ zs, z%2=0 ∧ -36 ≤ z ∧ z ≤ 36 := by
  have ax := d.rectangle 0 (by decide)
  refine ⟨ax.size,ax.nd,ax.sym,ax.nz,?_⟩
  intro z hz
  have := Imbalance.shifted_range hz
  omega

private theorem odd_coord (ts : List Nat) :
    ((axis ts).filter fun z => z%2 == 1).length = (byParity id ts 0).length := by
  rw [axis,List.filter_map,List.length_map,byParity]
  congr 2
  funext n
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,id_eq,beq_iff_eq]
  omega

theorem Fixed.odd_rows (d : Fixed qs) :
    ((qY qs).filter fun z => z%2 == 1).length = 19 := by
  rw [qY,odd_coord]
  have e : (byParity id (qs.map Prod.snd) 0).length =
      (cellGroup qs 0 0).length + (cellGroup qs 1 0).length := by
    simpa only [byParity,cellGroup,List.filter_map,List.length_map,Function.comp_def,
      id_eq,List.filter_filter] using (parity_lengths Prod.fst (byParity Prod.snd qs 0)).symm
  rw [e,d.parity.2.2.1,d.parity.2.2.2.2.1]

/-- The unique duplicate among the centred queen rows is even. -/
theorem Fixed.row_repeat (d : Fixed qs) :
    let os := axis ((List.range 75).filter (qs.map Prod.snd).contains)
    ∃ r ∈ os, r%2=0 ∧ os.Nodup ∧ (qY qs).Perm (r :: os) := by
  intro os
  have nd : os.Nodup := axis_nd (List.nodup_range.sublist List.filter_sublist)
  have sub : os ⊆ qY qs := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp hn).2)
  have part : (os ++ rows qs).Perm (axis (List.range 75)) := by
    unfold os rows axis
    rw [← List.map_append]
    exact (List.filter_append_perm _ _).map _
  have yr : (rows qs).length=38 := by
    rw [rows,axis,List.length_map,← parity_lengths id]
    change vr qs 0 + vr qs 1 = 38
    rw [d.base.r0,d.base.r1]
  have lp := part.length_eq
  rw [List.length_append,yr,axis,List.length_map,List.length_range] at lp
  obtain ⟨extra,p⟩ := Even.extraction _ _ nd sub
  have le := p.length_eq
  rw [qY,axis,List.length_map,List.length_map,d.base.len,List.length_append] at le
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp (show extra.length = 1 by omega)
  have pr : (qY qs).Perm (r::os) := p.trans List.perm_append_comm
  refine ⟨r,?_,?_,nd,pr⟩
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (pr.symm.subset List.mem_cons_self)
    have bound : n < 75 := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
      exact (d.base.ok.2 _ hq).2
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_range.mpr bound,List.contains_iff_mem.mpr hn⟩)
  · have a := (part.filter (fun z => z%2 == 1)).length_eq
    rw [List.filter_append,List.length_append,rows,odd_coord (vacant 75 (qs.map Prod.snd)),odd_coord (List.range 75)] at a
    rw [show (byParity id (List.range 75) 0).length=38 by decide] at a
    change ((os.filter fun z => z%2 == 1).length + vr qs 0 = 38) at a
    rw [d.base.r0] at a
    have b := (pr.filter (fun z => z%2 == 1)).length_eq
    rw [d.odd_rows,List.filter_cons] at b
    by_cases hr : r%2=1
    · rw [if_pos (beq_iff_eq.mpr hr),List.length_cons] at b
      omega
    · omega


/-- A common list of nineteen distinct labels covers each of the
two 20 by 19 products. Row index j refers to the original board. -/
theorem Fixed.common_grid (d : Fixed qs) (j : Nat) (hj : j ≤ 1) :
    let zs := BoardReflection.coords (BoardReflection.columns qs 1) 0
    let ys := BoardReflection.coords (BoardReflection.rows qs j) 0
    let ls := BoardReflection.diff (BoardReflection.groupAt qs 1 j) 0 0
    ys.length = 19 ∧ ys.Nodup ∧ ls.length = 19 ∧ ls.Nodup ∧ ZI.Cover zs ys ls ls := by
  have ax := d.rectangle j hj
  refine ⟨?_,Imbalance.shifted_nd _ _ _,?_,ax.ndD 0,ax.cover 0⟩
  · rw [BoardReflection.coords,List.length_map]
    change vr qs j = 19
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact d.base.r0
    · exact d.base.r1
  · simp only [BoardReflection.diff,Spacing.D,List.length_map,ax.num]

end Queen75.Lift
