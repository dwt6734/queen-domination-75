import Queen75.UnequalShiftTransport

/-! The two spare labels after translation, using the counts of odd labels. -/
namespace Queen75.Unequal
open Queen75.Large Shift

private theorem unchanged {a b p : Int} {s l : List Int}
    (w : (s.map (fun z => 2*z)).Perm (sub l p))
    (os : (s.filter (fun z => z%2 == 1)).length=8)
    (perm : (sub l p).Perm (kernelLabels ++ [a,b])) : ∀ z ∈ [a,b], z%4=0 := by
  let test := fun z : Int => z%4 != 0
  have m := ((w.trans perm).filter test).length_eq
  have e : test ∘ (fun z => 2*z) = (fun z : Int => z%2 == 1) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def,test]; omega
  rw [List.filter_map,e,List.length_map,os,List.filter_append,List.length_append,
    show (kernelLabels.filter test).length=8 by decide +kernel] at m
  intro z hz
  simp only [List.filter_cons,List.filter_nil,test,bne_iff_ne] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  split at m <;> split at m <;> simp at m <;> omega

private theorem shifted {a b p r : Int} {s l : List Int}
    (w : (s.map (fun z => 2*z)).Perm (sub l p))
    (os : (s.filter (fun z => z%2 == 1)).length=10)
    (delta : (r-p)%4=2)
    (perm : (sub l r).Perm (kernelLabels ++ [a,b])) : ∃ z ∈ [a,b], z%4=2 := by
  let test := fun z : Int => z%4 != 2
  let move := fun z : Int => z-(r-p)
  have trans : (sub l p).map move = sub l r := by
    simp only [sub,List.map_map,Function.comp_def,move]
    apply List.map_congr_left
    intro z hz
    omega
  have w' := w.map move
  rw [trans,List.map_map] at w'
  have m := ((w'.trans perm).filter test).length_eq
  have e : test ∘ (move ∘ (fun z => 2*z)) = (fun z : Int => z%2 == 1) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def,test,move]; omega
  rw [List.filter_map,e,List.length_map,os,List.filter_append,List.length_append,
    show (kernelLabels.filter test).length=9 by decide +kernel] at m
  simp only [List.filter_cons,List.filter_nil,test,bne_iff_ne] at m
  by_cases h : a%4=2
  · exact ⟨a,by simp,h⟩
  · refine ⟨b,by simp,?_⟩
    split at m <;> split at m <;> simp at m <;> omega

theorem Placed.residue {qs : List Cell} {i j : Nat} {p q e d₁ d₂ s₁ s₂ : Int}
    {f t : Bool} {r u d s : List Int} (w : Placed qs i j p q f r u d s)
    (sg : e=1 ∨ e= -1) (od : (d.filter (fun z => z%2 == 1)).length=10)
    (os : (s.filter (fun z => z%2 == 1)).length=8)
    (pd : (diffAll qs (p+dx f t e) (q+dy t e)).Perm (kernelLabels ++ [d₁,d₂]))
    (ps : (sumAll qs (p+dx f t e) (q+dy t e)).Perm (kernelLabels ++ [s₁,s₂])) :
    if f then (∀ z ∈ [d₁,d₂], z%4=0) ∧ (t=true → ∃ z ∈ [s₁,s₂], z%4=2)
    else (∀ z ∈ [s₁,s₂], z%4=0) ∧ (t=true → ∃ z ∈ [d₁,d₂], z%4=2) := by
  unfold diffAll at pd
  unfold sumAll at ps
  cases f with
  | false =>
    rw [show q+dy t e+(p+dx false t e)=q+p by cases t <;> simp [dx,dy,negate] <;> omega] at ps
    refine ⟨unchanged (p:=q+p) (l:=_) w.sum os ps,?_⟩
    intro et
    subst t
    apply shifted (p:=q-p) (l:=_) w.diff od _ pd
    simp only [dx,dy,negate,Bool.false_eq_true,↓reduceIte]
    omega
  | true =>
    rw [show q+dy t e-(p+dx true t e)=q-p by cases t <;> simp [dx,dy,negate] <;> omega] at pd
    refine ⟨unchanged (p:=q-p) (l:=_) w.sum os pd,?_⟩
    intro et
    subst t
    apply shifted (p:=q+p) (l:=_) w.diff od _ ps
    simp only [dx,dy,negate,↓reduceIte]
    omega

end Queen75.Unequal
