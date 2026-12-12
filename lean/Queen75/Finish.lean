import Queen75.Front
import Queen75.FourthConclusion
import Queen75.UnequalBounds
import Queen75.UnequalRestricted
import Queen75.OddApply
import Queen75.FourthUnequalApply

/-!
# From any dominating list of length 38 to a failed integer inequality

The three families of finite checks are kept separate here to make their
roles explicit. The module Exact supplies proofs of all three families.
-/
namespace Queen75
open Four Large

theorem no38_of_checks
    (same : ∀ a ∈ bandEnds, FourthLP.Complete a)
    (even : ∀ a ∈ bandEnds, FourthLP.Restricted.Complete a)
    (odd : ∀ a ∈ OddLP.oddEnds, OddLP.Complete a) :
    ¬ HasCover 75 38 := by
  rintro ⟨qs,ok,len,dom⟩
  obtain ⟨small,ht⟩ := narrow ok dom len
  have bal := balanced38 ok dom len
  obtain ⟨i,j,sel⟩ := select_final_grid ok dom bal small ht
  have cap := fun p q => (mod_three_one_repeat ok dom bal ht p q).2
  obtain ⟨a,b,sp⟩ := selected_mod_four sel
  rcases sp.counts with ⟨_,⟨d,s⟩|⟨d,s⟩⟩|⟨_,lab⟩
  · obtain ⟨p,q,w⟩ := Large.nine sel sp d s
    exact w.of_complete sel sp (cap p q) ok len same
  · obtain ⟨p,q,w⟩ := Large.ten sel sp d s
    exact w.of_complete sel sp (cap p q) ok len same
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,w,h,od,os⟩ := Unequal.strips sel sp lab cap

    obtain ⟨p,q,A,m,n,e,f,g,l,alt,mx,my,pd,ps,res⟩ := w.restricted sel h od os
    rcases alt with ⟨ha,pi,qj⟩|⟨ha,pj,qi⟩
    · obtain ⟨tc,rc⟩ := Unequal.sides sel sp lab pi qj
      exact FourthLP.Restricted.impossible sel ok len pi qj even A ha mx my pd ps res tc rc
    · exact OddLP.impossible sel ok len pj qi odd (A:=A) ha mx my pd ps res

end Queen75
