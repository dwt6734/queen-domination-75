import Queen75.FourthLPApply

/-!
# The residual endpoint configurations

The common list alternative is excluded by the integer charge tests.
Each surviving branch omits the same absolute endpoint on both axes.
The additional diagonal labels satisfy one of the three alternatives
in Outer.ABC after a possible exchange of the two directions.
-/

namespace Queen75.Large
open Queen75.Four

def Outer.Special (A m n : Int) (d s : List Int) : Prop :=
  let B := A-18
  let L := 2*A-18
  (m=A ∧ n=A ∧ Outer.ABC L (-18) (-L) d s) ∨
  (m= -A ∧ n= -A ∧ Outer.ABC L 18 L d s) ∨
  (m=B ∧ n=B ∧ Outer.ABC L 18 (-L) d s) ∨
  (m= -B ∧ n= -B ∧ Outer.ABC L (-18) L d s) ∨
  (m= -A ∧ n=A ∧ Outer.ABC L (-18) (-L) s d) ∨
  (m=A ∧ n= -A ∧ Outer.ABC L 18 L s d) ∨
  (m= -B ∧ n=B ∧ Outer.ABC L 18 (-L) s d) ∨
  (m=B ∧ n= -B ∧ Outer.ABC L (-18) L s d)

def ExceptionalBand (qs : List Cell) (i j : Nat) (p q : Int) : Prop :=
  ∃ A ∈ bandEnds, ∃ m n d₁ d₂ s₁ s₂ : Int,
    (Z A).Perm (m :: sub (axis (cols qs i)) p) ∧
    (Z A).Perm (n :: sub (axis (rows qs j)) q) ∧
    (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]) ∧
    (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂]) ∧
    Outer.Special A m n [d₁,d₂] [s₁,s₂]

theorem Chart.special {qs : List Cell} {i j : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j)
    (tests : ∀ a ∈ bandEnds, FourthLP.Tests a)
    (data : Chart qs i j p q) :
    ExceptionalBand qs i j p q := by
  obtain ⟨A,hA,m,n,d₁,d₂,s₁,s₂,mx,my,pd,ps,cases⟩ := data
  rcases cases with h|h
  · exact (FourthLP.eliminate_common sel ok len pi qj hA (tests A hA) mx my pd ps h).elim
  · exact ⟨A,hA,m,n,d₁,d₂,s₁,s₂,mx,my,pd,ps,h⟩

end Queen75.Large
