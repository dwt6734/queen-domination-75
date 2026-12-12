import Queen75.ARef

/-!
The enlarged opposite reference interval in Appendix A.3. A missing
reference endpoint forces one or two omissions there. The argument uses
list lengths with multiplicities, without requiring distinct labels.
-/
namespace Queen75.Even

private theorem missing {J : Int} {r : List Int} (hj : -1 ≤ J)
    (hr : (r.length:Int) < J+1) : ∃ w, w ∈ ref J ∧ w ∉ r := by
  by_cases h : ∃ w, w ∈ ref J ∧ w ∉ r
  · exact h
  exfalso
  have hs : ref J ⊆ r := by
    intro w hw
    by_cases hm : w ∈ r
    · exact hm
    · exact False.elim (h ⟨w,hw,hm⟩)
  have := size (nd_ref _) hs
  have := len_ref hj
  omega

private theorem paired {J e f m w : Int} {l r : List Int} (hc : Meet J e f l r)
    (hm : Rim J m) (hj : 0 ≤ J) (hn : m ∉ l) (hw : w ∈ ref (37-J)) (ho : w ∉ r) :
    m-e = w-f ∨ m-e = -(w-f) := by
  have := mem_ref.mp hw
  unfold Rim at hm
  exact hc m w (by omega) (by omega) (by omega) hn ho

theorem unique {J e f m : Int} {l r : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hc : Meet J e f l r) (hr : (r.length:Int) ≤ 37-J)
    (he : 0 < e) (hm : Rim J m) (hn : m ∉ l) : -m ∈ l := by
  by_cases h : -m ∈ l
  · exact h
  exfalso
  obtain ⟨w,hw,ho⟩ := missing (J:=37-J) (r:=r) (by omega) (by omega)
  have h₁ := paired hc hm (by omega) hn hw ho
  unfold Rim at hm
  have h₂ := paired hc (m:=-m) (by unfold Rim; omega) (by omega) h hw ho
  omega

private theorem edge_of_missing {J w : Int} {r : List Int} (hi : Inside (35-J) r)
    (hw : w ∈ ref (37-J)) (ho : w ∉ r) : Edge (35-J) w := by
  have := mem_ref.mp hw
  unfold Edge Rim
  by_cases h : -(35-J)+2 ≤ w ∧ w ≤ (35-J)-2
  · exact False.elim (ho (hi w (by omega) h.1 h.2))
  · omega

private theorem cover_two {J e f m w u : Int} {l r : List Int} (hj : 3 ≤ J)
    (hc : Meet J e f l r) (hm : Rim J m) (hn : m ∉ l)
    (hw : w ∈ ref (37-J)) (ho : w ∉ r) (hu : u ∈ ref (37-J)) (hp : u ∉ r)
    (hne : u ≠ w) : u+w = 2*f ∧ ref (37-J) ⊆ u :: w :: r := by
  have h₁ := paired hc hm (by omega) hn hw ho
  have h₂ := paired hc hm (by omega) hn hu hp
  refine ⟨by omega,?_⟩
  intro z hz
  by_cases h : z ∈ r
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have h₃ := paired hc hm (by omega) hn hz h
  simp only [List.mem_cons]
  omega

private theorem cost_step {J : Int} (hj : 3 ≤ J) :
    cost (J+2) = cost J + 2*((J+2)*(J+2)) := by
  have hs : ref (J+2) ⊆ (J+2) :: -(J+2) :: ref J := by
    intro z hz
    have := mem_ref.mp hz
    simp only [List.mem_cons,mem_ref]
    omega
  have hh : (((J+2) :: -(J+2) :: ref J).length:Int) = J+2+1 := by
    simp only [List.length_cons]
    have := len_ref (J:=J) (by omega)
    omega
  have hp := ref_exact (by omega) hs hh
  have hq : sq ((J+2) :: -(J+2) :: ref J) = cost (J+2) :=
    perm_sum (hp.map (fun z => z*z))
  change (J+2)*(J+2) + (-(J+2)* -(J+2) + cost J) = _ at hq
  rw [Int.neg_mul_neg] at hq
  omega

theorem holes {J e f m n : Int} {l r : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
    (hc : Meet J e f l r) (hi : Inside (35-J) r) (hm : Rim J m) (hn : m ∉ l)
    (hs : (r.length:Int) = (35-J)+1+n) (hk : n=0 ∨ n=1) :
    ∃ w, Edge (35-J) w ∧ w ∉ r ∧ (m-e = w-f ∨ m-e = -(w-f)) ∧
      ((n=1 ∧ r.sum = -w) ∨
      ∃ u, Edge (35-J) u ∧ u ∉ r ∧ u ≠ w ∧ u+w=2*f ∧
        (n=0 → r.sum = -2*f) ∧
        (n=1 → sq r + u*u + w*w =
          cost (35-J) + 2*((37-J)*(37-J)) + (r.sum+2*f)*(r.sum+2*f))) := by
  obtain ⟨w,hw,ho⟩ := missing (J:=37-J) (r:=r) (by omega) (by omega)
  refine ⟨w,edge_of_missing hi hw ho,ho,paired hc hm (by omega) hn hw ho,?_⟩
  have hwlen : ((w::r).length:Int) = 37-J+n := by
    simp only [List.length_cons]
    omega
  by_cases h : ref (37-J) ⊆ w::r
  · left
    have := size (nd_ref _) h
    have := len_ref (J:=37-J) (by omega)
    have hp := ref_exact (by omega) h (by omega)
    have hsum := perm_sum hp
    rw [List.sum_cons,sum_ref (by omega) (by omega)] at hsum
    omega
  right
  have h₂ : ∃ u, u ∈ ref (37-J) ∧ u ∉ w::r := by
    by_cases he : ∃ u, u ∈ ref (37-J) ∧ u ∉ w::r
    · exact he
    exfalso
    apply h
    intro u hu
    by_cases hx : u ∈ w::r
    · exact hx
    exact False.elim (he ⟨u,hu,hx⟩)
  obtain ⟨u,hu,hnw⟩ := h₂
  have hp : u ∉ r := fun h => hnw (List.mem_cons_of_mem _ h)
  have hne : u ≠ w := fun h => hnw (List.mem_cons.mpr (.inl h))
  obtain ⟨hmid,hcov⟩ := cover_two hj hc hm hn hw ho hu hp hne
  refine ⟨u,edge_of_missing hi hu hp,hp,hne,hmid,?_,?_⟩
  · intro hz
    have h₃ := ref_exact (by omega) hcov (by simp only [List.length_cons]; omega)
    have hsum := perm_sum h₃
    rw [List.sum_cons,List.sum_cons,sum_ref (by omega) (by omega)] at hsum
    omega
  · intro hz
    have h₃ := ref_extra (by omega) (by omega) hcov (by simp only [List.length_cons]; omega)
    have hsum : (u::w::r).sum = r.sum+2*f := by simp only [List.sum_cons]; omega
    rw [hsum] at h₃
    have hq : u*u+(w*w+sq r) = (r.sum+2*f)*(r.sum+2*f) + cost (37-J) :=
      perm_sum (h₃.map (fun z => z*z))
    have hstep := cost_step (J:=35-J) (by omega)
    rw [show 35-J+2 = 37-J by omega] at hstep
    omega
end Queen75.Even
