import Queen75.ARef

/-!
# Appendix A.3. Changes to a reference interval

Adjoin a missing endpoint when necessary. The resulting list admits
a permutation into the reference interval plus at most two entries.
All first and second moments below count multiplicities.
-/
namespace Queen75.Even

private theorem full_interval {J : Int} {l : List Int}
    (hi : Inside J l) (h : Level J l) : ref J ⊆ l := by
  intro z hz
  obtain ⟨hp,lo,up⟩ := mem_ref.mp hz
  by_cases h₁ : z = J
  · exact h₁.symm ▸ h.1
  by_cases h₂ : z = -J
  · exact h₂.symm ▸ h.2
  exact hi z hp (by omega) (by omega)

private theorem restore {J m : Int} {l : List Int}
    (hi : Inside J l) (hm : Rim J m) (hp : -m ∈ l) : ref J ⊆ m :: l := by
  apply full_interval
  · intro z h a b
    exact List.mem_cons_of_mem _ (hi z h a b)
  · rcases hm with h|h
    · subst m
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hp⟩
    · subst m
      rw [Int.neg_neg] at hp
      exact ⟨List.mem_cons_of_mem _ hp,List.mem_cons_self⟩

private theorem square_bounds {z : Int} (ha : -36 ≤ z) (hb : z ≤ 36) :
    0 ≤ z*z ∧ z*z ≤ 1296 := by
  have h := Int.mul_nonneg (show 0 ≤ 36-z by omega) (show 0 ≤ 36+z by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm z 36] at h
  refine ⟨?_,by omega⟩
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem sq_perm {l r : List Int} (h : l.Perm r) : sq l = sq r :=
  perm_sum (h.map _)

/-- Without an extra label the full interval determines the whole list. -/
theorem exactCore {J : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hs : Side J l) (hi : Inside J l) (h : Level J l) :
    l.sum=0 ∧ sq l = cost J ∧ J+2 ∉ l ∧ -(J+2) ∉ l := by
  have p := ref_exact (by omega) (full_interval hi h) hs.len
  refine ⟨(perm_sum p).trans (sum_ref (by omega) (by omega)),sq_perm p,?_,?_⟩ <;>
    intro hh <;> have := mem_ref.mp (p.subset hh) <;> omega

/-- With one extra label the residual entry is the full sum. -/
theorem exactExtra {J e : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hs : Side J l) (hi : Inside J (e::l)) (h : Level J (e::l)) :
    let y := e+l.sum
    sq l + e*e = cost J + y*y ∧
    (y≠e → -J ≤ e ∧ e ≤ J ∧ -36 ≤ y ∧ y ≤ 36) ∧
    (J+2 ∈ e::l → y=J+2) ∧ (-(J+2) ∈ e::l → y=-(J+2)) := by
  intro y
  have p : (e :: l).Perm (y :: ref J) := by
    apply ref_extra (by omega) (by omega) (full_interval hi h)
    rw [List.length_cons]
    have := hs.len
    omega
  refine ⟨?_,?_,?_,?_⟩
  · have he := sq_perm p
    change e*e + sq l = y*y + cost J at he
    omega
  · intro hy
    have he := (List.mem_cons.mp (p.subset List.mem_cons_self)).resolve_left (Ne.symm hy)
    have hy' := (List.mem_cons.mp (p.symm.subset List.mem_cons_self)).resolve_left hy
    have := mem_ref.mp he
    have := hs.mem y hy'
    omega
  · intro h'
    rcases List.mem_cons.mp (p.subset h') with eq|hh
    · exact eq.symm
    · have := mem_ref.mp hh
      omega
  · intro h'
    rcases List.mem_cons.mp (p.subset h') with eq|hh
    · exact eq.symm
    · have := mem_ref.mp hh
      omega

/-- A single missing endpoint forces a nonzero change of sum. -/
theorem single {J m : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hs : Side J l) (hi : Inside J l) (hm : Rim J m) (hn : m ∉ l) (hp : -m ∈ l) :
    l.sum ≠ 0 ∧ -36 ≤ m+l.sum ∧ m+l.sum ≤ 36 ∧
    sq l + m*m = cost J + (m+l.sum)*(m+l.sum) ∧ sq l ≤ cost J + 1296 := by
  have p : (m :: l).Perm ((m+l.sum) :: ref J) := by
    apply ref_extra (by omega) (by omega) (restore hi hm hp)
    rw [List.length_cons]
    have := hs.len
    omega
  have hnz : l.sum ≠ 0 := by
    intro h
    rw [h,Int.add_zero] at p
    have hm' : m ∈ ref J := by
      apply mem_ref.mpr
      unfold Rim at hm
      omega
    exact hn (p.cons_inv.symm.subset hm')
  have hmem : m+l.sum ∈ l :=
    (List.mem_cons.mp (p.symm.subset List.mem_cons_self)).resolve_left (by omega)
  obtain ⟨a,b,_⟩ := hs.mem _ hmem
  have he := sq_perm p
  change m*m + sq l = (m+l.sum)*(m+l.sum) + cost J at he
  have sy := square_bounds a b
  unfold Rim at hm
  have sm := square_bounds (z := m) (by omega) (by omega)
  exact ⟨hnz,a,b,by omega,by omega⟩

private theorem ref_two {J : Int} {l : List Int} (hj : 3 ≤ J)
    (hs : ref J ⊆ l) (hl : (l.length:Int) = J+3) :
    ∃ u w, l.Perm (u :: w :: ref J) := by
  obtain ⟨r,p⟩ := extraction _ _ (nd_ref J) hs
  have h := p.length_eq
  rw [List.length_append] at h
  have hh := len_ref (J := J) (by omega)
  have hr : r.length = 2 := by omega
  match r with
  | [] => contradiction
  | [_] => simp at hr
  | [u,w] => exact ⟨u,w,p.trans List.perm_append_comm⟩
  | _::_::_::_ => simp only [List.length_cons] at hr; omega

/-- The squared half-difference in a same-parity pair. -/
private theorem half_difference {a b : Int} (hp : a%2=b%2) :
    (a-b)*(a-b) =
      4*(((a-b)/2).natAbs * (((a-b)/2).natAbs : Int)) := by
  have he : 2*((a-b)/2) = a-b := by omega
  rw [Int.natAbs_mul_self']
  calc
    (a-b)*(a-b) = (2*((a-b)/2))*(2*((a-b)/2)) := by rw [he]
    _ = _ := by
      rw [Int.mul_assoc,Int.mul_left_comm ((a-b)/2) 2,← Int.mul_assoc]
      rfl

private theorem pair_energy {a b : Int} (hp : a%2=b%2) :
    (a+b)*(a+b) + 4*(((a-b)/2).natAbs * (((a-b)/2).natAbs : Int)) =
      2*(a*a+b*b) := by
  rw [← half_difference hp]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-- If the sum stays fixed, two replacements change the energy by
twice a difference of small squares, which cannot realize the gap. -/
private theorem reject_gap {a m e u w : Int} (ha : 1 ≤ a) (ha' : a ≤ 19)
    (hm : -36 ≤ m ∧ m ≤ 36) (he : -36 ≤ e ∧ e ≤ 36)
    (hu : -36 ≤ u ∧ u ≤ 36) (hw : -36 ≤ w ∧ w ≤ 36)
    (pe : m%2 = e%2) (pu : u%2 = w%2) (hs : m+e=u+w) :
    gap a ≠ u*u+w*w-m*m-e*e := by
  have p := pair_energy pe
  have q := pair_energy pu
  rw [hs] at p
  have bad := two_changes a ha ha' ((m-e)/2).natAbs ((u-w)/2).natAbs
    (by omega) (by omega)
  omega

/-- An extra label and one missing endpoint allow at most two
changes to the reference list. -/
theorem double {J m e a : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hs : Side J l) (hi : Inside J (e::l)) (hm : Rim J m) (hn : m ∉ e::l)
    (hp : -m ∈ e::l) (ha : 1 ≤ a) (ha' : a ≤ 19) :
    sq l ≤ cost J + 2592 ∧ (l.sum=0 → sq l - cost J ≠ gap a) := by
  by_cases h : e ∈ ref J
  · have sub := restore hi hm hp
    obtain ⟨u,w,p⟩ := ref_two hj sub (by
      rw [List.length_cons,List.length_cons]
      have := hs.len
      omega)
    have he := mem_ref.mp h
    unfold Rim at hm
    have bound (z : Int) (hz : z ∈ m :: e :: l) :
        -36 ≤ z ∧ z ≤ 36 ∧ z%2 = J%2 := by
      rcases List.mem_cons.mp hz with h|h
      · omega
      rcases List.mem_cons.mp h with h|h
      · omega
      exact hs.mem z h
    obtain ⟨u₁,u₂,u₃⟩ := bound u (p.symm.subset List.mem_cons_self)
    obtain ⟨w₁,w₂,w₃⟩ := bound w
      (p.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    have en := sq_perm p
    change m*m + (e*e + sq l) = u*u + (w*w + cost J) at en
    constructor
    · have hm' := square_bounds (z := m) (by omega) (by omega)
      have he' := square_bounds (z := e) (by omega) (by omega)
      have hu := square_bounds u₁ u₂
      have hw := square_bounds w₁ w₂
      omega
    · intro hsum
      have ps := perm_sum p
      rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,
        sum_ref (by omega) (by omega)] at ps
      have bad := reject_gap (m := m) (e := e) (u := u) (w := w)
        ha ha' (by omega) (by omega) ⟨u₁,u₂⟩ ⟨w₁,w₂⟩ (by omega) (by omega) (by omega)
      omega
  · -- The extra label lies outside the reference interval.
    have hi' : Inside J l := by
      intro z a b c
      rcases List.mem_cons.mp (hi z a b c) with eq|hz
      · exact False.elim (h (mem_ref.mpr (by omega)))
      · exact hz
    have hp' : -m ∈ l := by
      rcases List.mem_cons.mp hp with eq|hz
      · unfold Rim at hm
        exact False.elim (h (mem_ref.mpr (by omega)))
      · exact hz
    have hn' : m ∉ l := fun h' => hn (List.mem_cons_of_mem _ h')
    have h₁ := single hj hj' hs hi' hm hn' hp'
    omega

end Queen75.Even
