import Queen75.FourthLPOrient
import Queen75.FourthLPSound

/-! # Applying the common-list tests to the translated board -/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four

theorem eliminate_common {qs : List Cell} {i j A : Nat} {p q m n d₁ d₂ s₁ s₂ : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds) (test : Tests A)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂]))
    (common : Outer.Common (2*(A:Int)-18) [d₁,d₂] [s₁,s₂]) : False := by
  obtain ⟨t,r⟩ := ranges sel pi qj hA mx my
  obtain ⟨c,e,f,g,h,ck,d,s,ge,hf,sub⟩ := choose hA test t r
    (Large.all_cover p q sel.otherCovered) pd ps common
  exact exclude sel ok len pi qj hA mx my d s ge hf c ck t r sub

end Queen75.FourthLP
