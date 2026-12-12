import Queen75.ARef

/-!
Mandatory interior for each parity class. Padding the opposite list by
the only two possible exceptional partners exhibits an impossible size
if an interior label is absent.
-/
namespace Queen75.Even

theorem interior {J e f : Int} {l r : List Int} (hj : J ≤ 36)
    (hc : Meet J e f l r) (hr : (r.length:Int) ≤ 37-J) : Inside J l := by
  intro z hp h1 h2
  by_cases h : z ∈ l
  · exact h
  exfalso
  have hs : ref (39-J) ⊆ (f+(z-e)) :: (f-(z-e)) :: r := by
    intro w hw
    have := mem_ref.mp hw
    simp only [List.mem_cons]
    by_cases hm : w ∈ r
    · exact .inr (.inr hm)
    have := hc z w hp (by omega) (by omega) h hm
    omega
  have hs' := size (nd_ref _) hs
  simp only [List.length_cons] at hs'
  have := len_ref (J:=39-J) (by omega)
  omega

private theorem sq_mono {l m : List Int} (hs : l ⊆ m) (hn : l.Nodup) :
    sq l ≤ sq m := by
  obtain ⟨r,hr⟩ := extraction _ _ hn hs
  have h : sq m = sq (r ++ l) :=
    perm_sum ((hr.trans List.perm_append_comm).map (fun z => z*z))
  rw [h]
  clear h hr
  induction r with
  | nil => exact Int.le_refl _
  | cons a t ih =>
    have h₁ : 0 ≤ a*a := by
      by_cases ha : 0 ≤ a
      · exact Int.mul_nonneg ha ha
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [List.cons_append,show sq (a :: (t ++ l)) = a*a+sq (t ++ l) by rfl]
    omega

private theorem sq_positive (l : List Int) : 0 ≤ sq l := by
  exact sq_mono (List.nil_subset l) .nil

private theorem large_interior {J : Int} {l : List Int} (hi : Inside J l)
    (hl : 33 ≤ J) : 10912 ≤ sq l := by
  by_cases h : J%2 = 1
  · have hs : ref 31 ⊆ l := by
      intro z hz
      have := mem_ref.mp hz
      exact hi z (by omega) (by omega) (by omega)
    have := sq_mono hs (nd_ref 31)
    rw [show sq (ref 31) = 10912 by decide] at this
    exact this
  · have hs : ref 32 ⊆ l := by
      intro z hz
      have := mem_ref.mp hz
      exact hi z (by omega) (by omega) (by omega)
    have := sq_mono hs (nd_ref 32)
    rw [show sq (ref 32) = 11968 by decide] at this
    omega

private theorem small_square {x : Int} (hs : 0 ≤ x) (hh : x ≤ 37) : x*x ≤ 1369 := by
  have := Int.mul_nonneg (show 0 ≤ 37-x by omega) (show 0 ≤ 37+x by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm x 37] at this
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cost_identity {L : Int} (hl : 0 ≤ L) (hh : L ≤ 36) (hp : L%2 = 0) :
    cost L + cost (35-L) = referenceEnergy (L/2+1) := by
  have cert : (List.range 19).all (fun i =>
      let j := 2*(i:Int)
      decide (cost j + cost (35-j) = referenceEnergy (j/2+1))) = true := by
    decide +kernel
  have h := of_decide_eq_true
    (List.all_eq_true.mp cert (L/2).toNat (List.mem_range.mpr (by omega)))
  change cost (2*((L/2).toNat:Int)) + cost (35-2*((L/2).toNat:Int)) =
    referenceEnergy (2*((L/2).toNat:Int)/2+1) at h
  rw [show 2*((L/2).toNat:Int) = L by omega] at h
  exact h

theorem shape_of_reduced {L e f : Int} {x y t v : List Int}
    (h : Reduced L e f x y t v) (laws : Laws) : Shape L e f x y t v := by
  have h₁ := h.lo
  have h₂ := h.hi
  have h₃ := h.even
  have hx := h.sx.len
  have hy := h.sy.len
  have ht := h.st.len
  have hv := h.sv.len
  have ix := interior (by omega) h.xy (by omega)
  have iy := interior (by omega) h.xy.swap (by omega)
  have it := interior (by omega) h.tv (by simp only [List.length_cons]; omega)
  have iv := interior (by omega) h.tv.swap (by simp only [List.length_cons]; omega)
  rw [show 35-(35-L) = L by omega] at iv
  refine ⟨h,laws,?_,?_,ix,iy,it,iv,cost_identity h₁ h₂ h₃⟩
  · by_cases hsmall : 4 ≤ L
    · exact hsmall
    have hb := h.bd
    have he := h.ep
    have hf := h.fp
    have := small_square (x:=e) (by omega) (by omega)
    have := large_interior iy (by omega)
    have hle := large_interior it (by omega)
    rw [show sq (e::t) = e*e+sq t by rfl] at hle
    have := sq_positive x
    have := sq_positive v
    have := h.en
    omega
  · by_cases hsmall : L ≤ 32
    · exact hsmall
    have hb := h.bd
    have he := h.ep
    have hf := h.fp
    have := small_square (x:=f) (by omega) (by omega)
    have := large_interior ix (by omega)
    have hle := large_interior iv (by omega)
    rw [show sq (f::v) = f*f+sq v by rfl] at hle
    have := sq_positive y
    have := sq_positive t
    have := h.en
    omega

end Queen75.Even
