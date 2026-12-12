import Queen75.FourthABCSound
import Queen75.FourthABCSelect
import Queen75.FourthABCAxis

/-!
# Exclusion of all exceptional endpoint configurations
-/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four

theorem impossible {qs : List Cell} {i j : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (all : ∀ a ∈ bandEnds, Complete a)
    (ex : ExceptionalBand qs i j p q)
    (labs : ∀ e f g h : Int, (diffAll qs p q).Perm (kernelLabels ++ [e,f]) →
      (sumAll qs p q).Perm (kernelLabels ++ [g,h]) → e%4=2 ∧ f%4=2 ∧ g%4=2 ∧ h%4=2) :
    False := by
  obtain ⟨a,ha,m,n,e,f,g,h,mx,my,pd,ps,sp⟩ := ex
  obtain ⟨om,eq,lab,imp⟩ := special_inputs sel ok pi qj ha mx my pd ps sp (labs e f g h pd ps)
  obtain ⟨rt,rr⟩ := ranges sel pi qj ha mx my
  obtain ⟨c,x,y,v,tx,ty,gk⟩ := select ha (all a ha) om eq rt rr
    (Large.all_cover p q sel.otherCovered) pd ps imp
  exact Exceptional.exclude sel ok len pi qj ha mx my pd ps sp lab (by omega) c v rt rr tx ty gk

end Queen75.FourthLP
