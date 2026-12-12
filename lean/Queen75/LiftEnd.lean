import Queen75.Lift

/-!
# The odd reflected column set with centre zero

The middle column forces the two diagonal lists to be permutations of
the vacant rows. Thus each occupied row is the midpoint of two vacant
ones and both endpoints are vacant. Covering cells on the endpoints
then injects a column class of size twenty into a row class of size
nineteen.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Imbalance
variable {qs : List Cell}

private theorem row_bound {y : Int} (hy : y ∈ rows qs) : -37 ≤ y ∧ y ≤ 37 := by
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hy
  have := (vacant_mem.mp hn).1
  omega

private theorem row_count (d : Base qs 0) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    (pieceY qs i).length = 19 := by
  have e : (pieceY qs i).length = vr qs (1-i).toNat := by
    rw [pieceY,rows,axis,List.filter_map,List.length_map,vr,byParity]
    congr 2
    funext n
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,id_eq,beq_iff_eq]
    omega
  rw [e]
  rcases (show (1-i).toNat=0 ∨ (1-i).toNat=1 by omega) with h|h
  · rw [h,d.r0]
  · rw [h,d.r1]

private theorem central_labels (d : Base qs 0) (z : 0 ∈ E qs 0) :
    J qs 0 ⊆ rows qs := by
  have sub : rows qs ⊆ J qs 0 := by
    intro y hy
    have h := d.cov 0 z y hy
    simpa using h
  obtain ⟨more,p⟩ := Even.extraction _ _ (rows_nd qs) sub
  have ry : (rows qs).length = 38 := by
    have e := parity_lengths id (vacant 75 (qs.map Prod.snd))
    change vr qs 0 + vr qs 1 = _ at e
    rw [rows,axis,List.length_map,← e,d.r0,d.r1]
  have l := p.length_eq
  rw [List.length_append,ry,J,List.length_map,diff,List.length_map,d.len] at l
  rw [List.eq_nil_of_length_eq_zero (show more.length=0 by omega),List.append_nil] at p
  exact p.subset

/-- If an endpoint were occupied, both its diagonal labels would be
that same endpoint, which is a vacant row. -/
private theorem ends (d : Base qs 0) (sub : J qs 0 ⊆ rows qs) {y : Int}
    (hy : y = 37 ∨ y = -37) : y ∈ rows qs := by
  let n := (y+37).toNat
  have en : (n:Int) - 37 = y := by unfold n; omega
  by_cases occ : n ∈ qs.map Prod.snd
  · obtain ⟨q,hq,eq⟩ := List.mem_map.mp occ
    have a : (q.2:Int) - q.1 + 0 ∈ rows qs := sub
      (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have b : (q.2:Int) + q.1 - 74 - 0 ∈ rows qs := sub (d.perm.symm.subset
      (List.mem_map_of_mem (List.mem_map_of_mem hq)))
    have := row_bound a
    have := row_bound b
    rwa [show y = (q.2:Int) - q.1 + 0 by omega]
  · exact List.mem_map.mpr ⟨n,vacant_mem.mpr ⟨by omega,occ⟩,en⟩

private def inward (x : Int) := if 0 < x then 37-x else -37-x

private theorem first_step (d : Base qs 0) (sub : J qs 0 ⊆ rows qs)
    {x : Int} (hx : x ∈ E qs 0) (nz : x ≠ 0) : inward x ∈ rows qs := by
  unfold inward
  split
  · rcases d.cov x hx 37 (ends d sub (.inl rfl)) with h|h
    · exact sub h
    · have := row_bound (sub h)
      omega
  · rcases d.cov x hx (-37) (ends d sub (.inr rfl)) with h|h
    · exact sub h
    · have := row_bound (sub h)
      omega

private theorem second_step (d : Base qs 0) (sub : J qs 0 ⊆ rows qs)
    (col : 37 ∈ E qs 0) {x : Int} (hx : x ∈ E qs 0) (nz : x ≠ 0)
    (bd : -37 ≤ x ∧ x ≤ 37) : -x ∈ rows qs := by
  by_cases edge : x = 37 ∨ x = -37
  · exact ends d sub (by omega)
  have hy := first_step d sub hx nz
  unfold inward at hy
  split at hy
  · rcases d.cov 37 col _ hy with a|b
    · rw [show -x = 37-x-37 by omega]
      exact sub a
    · have := row_bound (sub b)
      omega
  · rcases d.cov 37 col _ hy with a|b
    · have := row_bound (sub a)
      omega
    · rw [show -x = -37-x+37 by omega]
      exact sub b

theorem Base.central {qs : List Cell} (d : Base qs 0)
    (h : (E qs 0).length=37 ∨ (E qs 0).length=39) : False := by
  have nd : (E qs 0).Nodup := nd_distinct _
  have sy : Symmetric (E qs 0) := mirror_symm _
  have zero : 0 ∈ E qs 0 := by
    by_cases z : 0 ∈ E qs 0
    · exact z
    · have := symmetric_even nd sy z
      omega
  have sub := central_labels d zero
  obtain ⟨i,lo,hi,len,inside⟩ := d.big
  have nx : (X qs 0 i).Nodup := nd.sublist List.filter_sublist
  have sx : Symmetric (X qs 0 i) := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    have := beq_iff_eq.mp b
    exact List.mem_filter.mpr ⟨sy x a,beq_iff_eq.mpr (by omega)⟩
  have nz := symmetric_no_zero nx sx (by rw [len])
  have properties (x : Int) (hx : x ∈ X qs 0 i) :
      x ∈ E qs 0 ∧ x ≠ 0 ∧ x%2 = i ∧ -37 ≤ x ∧ x ≤ 37 := by
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    have := beq_iff_eq.mp b
    obtain ⟨z,hz,ex⟩ := List.mem_map.mp (inside x hx)
    obtain ⟨n,hn,ez⟩ := List.mem_map.mp hz
    have := (vacant_mem.mp hn).1
    exact ⟨a,fun e => nz (e ▸ hx),by omega,by omega,by omega⟩
  by_cases col : 37 ∈ E qs 0
  · have inject : X qs 0 i ⊆ pieceY qs i := by
      intro x hx
      obtain ⟨a,b,_,bd⟩ := properties _ (sx _ hx)
      have y := second_step d sub col a b bd
      rw [Int.neg_neg] at y
      exact List.mem_filter.mpr ⟨y,beq_iff_eq.mpr (properties _ hx).2.2.1⟩
    have e := Even.size nx inject
    rw [len,row_count d i ⟨lo,hi⟩] at e
    omega
  · have strict (x : Int) (hx : x ∈ X qs 0 i) : -37 < x ∧ x < 37 := by
      obtain ⟨a,_,_,bd⟩ := properties x hx
      have p : x ≠ 37 := fun e => col (e ▸ a)
      have q : -x ≠ 37 := fun e => col (e ▸ (sy x a))
      omega
    have inj : ((X qs 0 i).map inward).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nx
      intro x y hx hy ne
      have := strict x hx
      have := strict y hy
      change inward x ≠ inward y
      unfold inward
      split <;> split <;> omega
    have into : (X qs 0 i).map inward ⊆ pieceY qs (1-i) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨a,b,par,_⟩ := properties x hx
      refine List.mem_filter.mpr ⟨first_step d sub a b,beq_iff_eq.mpr ?_⟩
      unfold inward
      split <;> omega
    have e := Even.size inj into
    rw [List.length_map,len,row_count d (1-i) (by omega)] at e
    omega

end Queen75.Lift
