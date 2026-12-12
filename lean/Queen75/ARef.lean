import Queen75.AShape

/-!
Reference intervals for Appendix A.3.
The list ref J is the parity interval from -J to J in steps of two.
-/
namespace Queen75.Even

theorem mem_ref {z J : Int} : z ∈ ref J ↔ z%2 = J%2 ∧ -J ≤ z ∧ z ≤ J := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨hp,hl,hu⟩
    exact List.mem_map.mpr ⟨((z+J)/2).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem len_ref {J : Int} (hj : -1 ≤ J) : ((ref J).length:Int) = J+1 := by
  simp only [ref,List.length_map,List.length_range]
  omega

theorem nd_ref (J : Int) : (ref J).Nodup := by
  unfold ref List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem sum_ref {J : Int} (hj : -1 ≤ J) (hh : J ≤ 40) : (ref J).sum = 0 := by
  have cert : (List.range 42).all (fun i =>
      decide ((ref ((i:Int)-1)).sum = 0)) = true := by decide +kernel
  have h := of_decide_eq_true
    (List.all_eq_true.mp cert (J+1).toNat (List.mem_range.mpr (by omega)))
  rw [show ((J+1).toNat:Int)-1 = J by omega] at h
  exact h

theorem ref_exact {J : Int} {l : List Int} (hj : -1 ≤ J) (hs : ref J ⊆ l)
    (hl : (l.length:Int) = J+1) : l.Perm (ref J) := by
  obtain ⟨r,hr⟩ := extraction _ _ (nd_ref J) hs
  have h := hr.length_eq
  rw [List.length_append] at h
  have := len_ref hj
  have hz : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hz,List.append_nil] at hr
  exact hr

theorem ref_extra {J : Int} {l : List Int} (hj : -1 ≤ J) (hh : J ≤ 40)
    (hs : ref J ⊆ l) (hl : (l.length:Int) = J+2) : l.Perm (l.sum :: ref J) := by
  obtain ⟨r,hr⟩ := extraction _ _ (nd_ref J) hs
  have h := hr.length_eq
  rw [List.length_append] at h
  have := len_ref hj
  have hr1 : r.length = 1 := by omega
  match r with
  | [] => contradiction
  | [x] =>
    have hp : l.Perm (x :: ref J) := hr.trans List.perm_append_comm
    have hsum := perm_sum hp
    rw [List.sum_cons,sum_ref hj hh,Int.add_zero] at hsum
    rw [hsum]
    exact hp
  | _::_::_ => simp only [List.length_cons] at hr1; omega

end Queen75.Even
