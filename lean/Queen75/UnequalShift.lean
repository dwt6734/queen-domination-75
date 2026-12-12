import Queen75.UnequalShiftTable
import Queen75.UnequalShiftTransport
import Queen75.UnequalShiftExtras

/-! # Reduction of both unequal profiles to endpoint alternatives -/
namespace Queen75.Unequal
open Queen75.Large Queen75.Four Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {qs : List Cell} {i j : Nat} {p q e k c : Int} {f : Bool} {r u d s : List Int}

set_option synthInstance.maxSize 32768 in
private theorem special_ok {a x y : Int} (h : special a x y d s = true) :
    Outer.Special a x y d s := by
  letI : Decidable (Outer.Special a x y d s) := by
    unfold Outer.Special Outer.ABC Outer.Cases
    infer_instance
  unfold special at h
  exact of_decide_eq_true h

theorem Shift.location {A : Nat} {t : Bool} (f : Bool) (sg : e=1 ∨ e= -1)
    (pi : p%2=i) (qj : q%2=j) (ij : i+j=1)
    (ok : (if t then [23,25,27,29,31,33,35,37].contains A else bandEnds.contains A) = true) :
    (A ∈ bandEnds ∧ (p+dx f t e)%2=i ∧ (q+dy t e)%2=j ∨
      A ∈ [23,25,27,29,31,33,35,37] ∧ (p+dx f t e)%2=j ∧ (q+dy t e)%2=i) := by
  cases t
  · left
    refine ⟨List.contains_iff_mem.mp ok,?_⟩
    cases f <;> simp [dx,dy,negate] <;> omega
  · right
    refine ⟨List.contains_iff_mem.mp ok,?_⟩
    cases f <;> simp [dx,dy,negate] <;> omega

theorem Placed.shift (w : Placed qs i j p q f r u d s) (sel : SelectedGrid qs i j)
    (h : Pattern r u d s e k c) :
    ∃ (P Q : Int) (A : Nat) (m n d₁ d₂ s₁ s₂ : Int),
      (A ∈ bandEnds ∧ P%2=i ∧ Q%2=j ∨
       A ∈ [23,25,27,29,31,33,35,37] ∧ P%2=j ∧ Q%2=i) ∧
      (Z A).Perm (m :: sub (axis (Four.cols qs i)) P) ∧
      (Z A).Perm (n :: sub (axis (Four.rows qs j)) Q) ∧
      (diffAll qs P Q).Perm (kernelLabels ++ [d₁,d₂]) ∧
      (sumAll qs P Q).Perm (kernelLabels ++ [s₁,s₂]) ∧
      Outer.Special A m n [d₁,d₂] [s₁,s₂] := by
  let t := decide (8 ∉ orient e d)
  have miss : t = true ↔ 8 ∉ orient e d := by simp [t]
  have ok := certified f t h.sign (w.k_ge sel h) (w.k_le sel h) h.endpoint
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ad,px⟩,py⟩,kd⟩,ks⟩,sp⟩ := ok
  obtain ⟨ax,ay⟩ := Shift.axes w h t
  obtain ⟨ld,ls⟩ := Shift.labels w h miss
  have cd : kernelLabels ⊆ dt f t e c :=
    fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp kd z hz)
  have cs : kernelLabels ⊆ st f t e c :=
    fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp ks z hz)
  obtain ⟨d₁,d₂,pd,fd⟩ := Shift.extra
    (by simp only [diffAll,sub,List.length_map]; exact (colour_sizes sel).2) cd ld
  obtain ⟨s₁,s₂,ps,fs⟩ := Shift.extra
    (by simp only [sumAll,sub,List.length_map]; exact (colour_sizes sel).2) cs ls
  exact ⟨p+dx f t e,q+dy t e,radius t k c,xm f t e k c,ym t e k c,d₁,d₂,s₁,s₂,
    location (t:=t) f h.sign w.pi w.qj sel.opposite ad,
    (perm_ok px).trans (.cons _ ax),(perm_ok py).trans (.cons _ ay),
    pd,ps,promote (special_ok sp) fd fs⟩

end Queen75.Unequal
