import Queen75.RowLift
import Queen75.VirtualSum

/-!
# Thirty-nine vacant columns and a class of twenty vacant rows

Reflect the rows using the common mean of the two rectangles. A
37-row board would have an impossible virtual row. With 38 rows the
reflected grid is already present. The repeated row has coordinate
76 times the integral mean, hence is the central row.
-/
namespace Queen75.Full

structure Row39 (qs : List Cell) : Prop where
  ok : Legal 75 qs
  dom : Dominates 75 qs
  bal : Balanced19 qs
  len : qs.length = 38
  nx : (cols qs).length = 39
  ny : (rows qs).length = 38
  sy : (rows qs).sum = 0
  sv : (qY qs).sum = 0
  sym : Imbalance.Symmetric (rows qs)
  perm : ((diff qs).map Neg.neg).Perm (plus qs)
  repeatAt : (qY qs).Perm (0 :: axis ((List.range 75).filter (qs.map Prod.snd).contains))
  ey : Even.sq (qY qs) + Even.sq (rows qs) = 35150
  twenty : vr qs 0 = 20 ∨ vr qs 1 = 20

theorem no39_37 {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hk : qs.length=38)
    (x : (cols qs).length=39) (y : (rows qs).length=37)
    (j : Nat) (hj : vr qs j=20) : False := by
  obtain ⟨b,s,_,ys,sub,nd,l,sym,_⟩ := row_lift_wide dom bal hk (by omega) (by omega) j hj
  exact virtual_impossible ok hk y s sub nd l sym

private theorem sum_joined (us vs : List Int) : (us ++ vs).sum = us.sum + vs.sum := by
  induction us with
  | nil => simp
  | cons u us ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Int.add_assoc]

/-- Record the repeated row as a permutation, retaining the exact
multiplicities for subsequent arguments. -/
private theorem repeated_centre {qs : List Cell} {b : Int} (ok : Legal 75 qs)
    (hk : qs.length=38) (y : (rows qs).length=38)
    (sy : (rows qs).sum=38*b) (sv : (qY qs).sum=38*b) :
    b=0 ∧ (qY qs).Perm (0 :: axis ((List.range 75).filter (qs.map Prod.snd).contains)) ∧
    Even.sq (qY qs) + Even.sq (rows qs) = 35150 := by
  let os := axis ((List.range 75).filter (qs.map Prod.snd).contains)
  have nd : os.Nodup := axis_nd (List.nodup_range.sublist List.filter_sublist)
  have sub : os ⊆ qY qs := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  have part : (os ++ rows qs).Perm (axis (List.range 75)) := by
    unfold os rows axis
    rw [← List.map_append]
    exact (List.filter_append_perm _ _).map _
  obtain ⟨r,ext⟩ := Even.extraction _ _ nd sub
  have ln := part.length_eq
  rw [List.length_append,y,axis,List.length_map,List.length_range] at ln
  have lr := ext.length_eq
  rw [List.length_append,qY,axis,List.length_map,List.length_map,hk] at lr
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show r.length=1 by omega)
  have p : (qY qs).Perm (z::os) := ext.trans List.perm_append_comm
  have whole : (qY qs ++ rows qs).Perm (z :: axis (List.range 75)) :=
    (p.append_right _).trans (.cons _ part)
  have total := Even.perm_sum whole
  rw [sum_joined,sv,sy,List.sum_cons,
    show (axis (List.range 75)).sum=0 by decide +kernel] at total
  have inside : -37 ≤ z ∧ z ≤ 37 := by
    have hz := p.symm.subset List.mem_cons_self
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    have := (ok.2 _ hq).2
    omega
  have zero : z=0 := by omega
  subst z
  refine ⟨by omega,p,?_⟩
  have e := Even.perm_sum (whole.map (fun z => z*z))
  rw [List.map_append,sum_joined,List.map_cons,List.sum_cons,
    show ((axis (List.range 75)).map (fun z => z*z)).sum=35150 by decide +kernel] at e
  exact e

theorem setup39 {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hk : qs.length=38)
    (x : (cols qs).length=39) (y : (rows qs).length=38)
    (j : Nat) (hj : vr qs j=20) : Row39 qs := by
  obtain ⟨b,sv,p,ys,sub,nd,l,sym,_⟩ := row_lift_wide dom bal hk (by omega) (by omega) j hj
  obtain ⟨r,pr⟩ := Even.extraction _ _ (rows_nd qs) sub
  have len := pr.length_eq
  rw [List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at pr
  have sy : (rows qs).sum=38*b := (Even.perm_sum pr).symm.trans (sum_centre nd l sym)
  obtain ⟨zero,rp,ey⟩ := repeated_centre ok hk y sy sv
  subst b
  simp only [Int.mul_zero,Int.zero_sub] at sy sv p sym
  refine ⟨ok,dom,bal,hk,x,y,sy,sv,fun u hu => pr.subset (sym u (sub hu)),p,rp,ey,?_⟩
  obtain ⟨n,hn⟩ := List.exists_mem_of_length_pos
    (show 0 < (byParity id (vacant 75 (qs.map Prod.snd)) j).length by
      change 0 < vr qs j
      omega)
  have hp : n%2=j := beq_iff_eq.mp (List.mem_filter.mp hn).2
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact .inl hj
  · exact .inr hj

end Queen75.Full
