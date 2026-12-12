import Queen75.Lift
import Queen75.HighCoeff

/-! The reflected columns need not be on the board. The row
mean is forced by the covering identity on the enlarged rectangle.
The accounting of actual queen rows remains valid there. -/
namespace Queen75.Lift
open Queen75.Full Queen75.Even
variable {qs : List Cell} {t : Int}

theorem Base.sizeY (d : Base qs t) :
    (vacant 75 (qs.map Prod.snd)).length = 38 := by
  have p := parity_lengths id (vacant 75 (qs.map Prod.snd))
  change vr qs 0 + vr qs 1 = _ at p
  rw [← p,d.r0,d.r1]

open Queen75.ZI in
theorem Base.meanY (d : Base qs t) (he : (Lift.E qs t).length = 40) :
    (J qs t).sum = (rows qs).sum := by
  have hl : (J qs t).length = 38 := by simp [J,diff,d.len]
  have hy : (rows qs).length = 38 := by simp [rows,axis,d.sizeY]
  have nx : (Lift.E qs t).Nodup := Imbalance.nd_distinct _
  have h := W_zero (k := 38) (r := 1) nx (rows_nd qs) d.cov (by omega) (by omega)
    (by decide) hl (by decide) 1 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),Int.add_zero,Int.zero_add] at h
  simp only [k37_38_38,k38_37_38,k38_38_38,k38_38_39,E_mul0,E_mul1,H_mul0,H_mul1,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  omega

theorem Base.label_energy (d : Base qs t) :
    (J qs t).sum = (qY qs).sum ∧
    sq (J qs t) = sq (qX qs) + sq (qY qs) - 38*t*t := by
  obtain ⟨sd,sp,ed,ep⟩ := Full.labels qs
  have nd : (diff qs).length=38 := by simp [diff,d.len]
  have np : (plus qs).length=38 := by simp [plus,d.len]
  obtain ⟨s,e⟩ := sq_translation (diff qs) t
  have f := (sq_translation (plus qs) (-t)).2
  rw [sd,d.qsum,nd] at s
  change (J qs t).sum = _ at s
  refine ⟨by omega,?_⟩
  rw [ed,sd,d.qsum,nd] at e
  rw [ep,sp,d.qsum,np] at f
  have eq : sq (J qs t) = sq (K qs t) := perm_sum (d.perm.map _)
  rw [K,show (fun z : Int => z-t) = (fun z => z+ -t) by rfl] at eq
  change sq (J qs t) = _ at e
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_sub,
    Int.mul_add,Int.mul_assoc,Int.mul_left_comm t 38] at e f ⊢
  omega

theorem Base.row_energy (d : Base qs t) (he : (E qs t).length = 40) :
    (-18 ≤ (rows qs).sum ∧ (rows qs).sum ≤ 18) ∧
    sq (rows qs) + sq (qY qs) = 35150 + 4*(rows qs).sum*(rows qs).sum := by
  obtain ⟨r,_,bound,len,s,e⟩ := Full.accounting (ts := qs.map Prod.snd) (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (d.ok.2 q hq).2)
  rw [d.sizeY,List.length_map,d.len] at len
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  have ha := bound a List.mem_cons_self
  change (qY qs).sum + (rows qs).sum = [a].sum at s
  change sq (qY qs) + sq (rows qs) = 35150 + sq [a] at e
  rw [List.sum_cons,List.sum_nil,Int.add_zero,← d.label_energy.1,d.meanY he] at s
  rw [show sq [a] = a*a by simp [sq],← s,Int.mul_add,Int.add_mul] at e
  rw [Int.mul_assoc 4]
  omega

end Queen75.Lift
