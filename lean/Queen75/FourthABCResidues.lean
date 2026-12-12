import Queen75.FourthLPResult

/-! # Both residual list entries are congruent to two modulo four -/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four

private theorem slots {l : List Int} {p r e f : Int} (shift : (r-p)%4=2)
    (len : (sub (Four.pick l r) p).length = 10)
    (perm : (sub l p).Perm (kernelLabels ++ [e,f])) : e%4=2 ∧ f%4=2 := by
  let P := fun x : Int => x%4 == 2
  have eq : (sub l p).filter P = sub (Four.pick l r) p := by
    simp only [sub,List.filter_map,Four.pick]
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def,P]
    omega
  have n := (perm.filter P).length_eq
  rw [eq,len,List.filter_append,List.length_append,
    show (kernelLabels.filter P).length = 8 by decide +kernel] at n
  simp only [List.filter_cons,P,beq_iff_eq,List.filter_nil] at n
  split at n <;> split at n <;> simp at n <;> omega

variable {qs : List Cell} {i j a b : Nat} {p q e f g h' : Int}

theorem nine_extras (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h'])) :
    e%4=2 ∧ f%4=2 ∧ g%4=2 ∧ h'%4=2 := by
  have := h.parity
  obtain ⟨lf,lg⟩ := h.mixed_size sel sp
  have hd := slots (r := (↑(b+2 : Nat):Int)-a) (p:=q-p) (by omega) lf pd
  have hs := slots (r := (↑(b+2 : Nat):Int)+a) (p:=q+p) (by omega) lg ps
  exact ⟨hd.1,hd.2,hs⟩

theorem ten_extras (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h'])) :
    e%4=2 ∧ f%4=2 ∧ g%4=2 ∧ h'%4=2 := by
  have := h.parity
  obtain ⟨lf,lg⟩ := h.main_size sel sp
  have hd := slots (r := (b:Int)-a) (p:=q-p) (by omega) lf pd
  have hs := slots (r := (b:Int)+a) (p:=q+p) (by omega) lg ps
  exact ⟨hd.1,hd.2,hs⟩

end Queen75.FourthLP
