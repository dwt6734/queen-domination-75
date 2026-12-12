import Queen75.FourthABCSound
import Queen75.UnequalABCCheck

namespace Queen75.FourthLP.Restricted
open Queen75.Large Queen75.Four

theorem exclude {qs : List Cell} {i j A : Nat} {p q : Int} {m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (sp : Outer.Restricted (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A))
    (eq : n.natAbs = m.natAbs)
    (c : Trial) (ck : valid c A = true)
    (t : Range A (sub (axis (cols qs j)) p))
    (r : Range A (sub (axis (rows qs i)) q))
    {x y : Int} (tx : Top (sub (axis (cols qs j)) p) x)
    (ty : Top (sub (axis (rows qs i)) q) y)
    (gk : gain c A m n x y = true) : False := by
  exact Exceptional.exclude_base sel ok len pi qj hA mx my pd ps eq c ck t r tx ty
    (gain_ok hA sp labs c x y gk)

end Queen75.FourthLP.Restricted

