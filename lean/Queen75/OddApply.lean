import Queen75.OddAxis
import Queen75.OddBill
import Queen75.OddSelect
import Queen75.OddSound

/-! # Exclusion of the odd shifted radius in the unequal split -/
namespace Queen75.OddLP
open Queen75.Large Queen75.Four

theorem impossible {qs : List Cell} {i j A : Nat} {p q m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=j) (qj : q%2=i) (allChecked : ∀ a ∈ oddEnds, Complete a)
    (ha : A ∈ oddEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (sp : Outer.Restricted (A:Int) m n [e,f] [g,h]) :
    False := by
  have om : (n.natAbs=A ∨ n.natAbs=A-18) ∧ (m=n ∨ m= -n) := by
    have lo : 23≤A := by simp [oddEnds] at ha; omega
    unfold Outer.Restricted at sp
    dsimp only at sp
    omega
  obtain ⟨lab,imp⟩ := special_inputs sel ok pi qj ha mx my pd ps om.1 om.2
  obtain ⟨rt,rr⟩ := ranges sel pi qj ha mx my
  obtain ⟨c,x,y,v,tx,ty,gk⟩ := select ha (allChecked A ha) om.1 om.2 rt rr
    (Large.all_cover p q sel.otherCovered) pd ps imp
  exact Queen75.OddLP.exclude sel ok len pi qj ha mx my pd ps
    (restricted_bill ha sp lab) (by omega) c v rt rr tx ty gk

end Queen75.OddLP
