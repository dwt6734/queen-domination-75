import Queen75.FourthLPResult

namespace Queen75.Large

def Outer.Limited (A L u v : Int) (d s : List Int) : Prop :=
  if A%2=0 then u ∈ s ∧ v ∈ s ∧ ∀ z ∈ d, z%4=0
  else L ∈ d ∧ -L ∈ d ∧ v ∈ s ∧ ∃ z ∈ s, z%4=2

def Outer.Restricted (A m n : Int) (d s : List Int) : Prop :=
  let B := A-18
  let L := 2*A-18
  (m=A ∧ n=A ∧ Outer.Limited A L (-18) (-L) d s) ∨
  (m= -A ∧ n= -A ∧ Outer.Limited A L 18 L d s) ∨
  (m=B ∧ n=B ∧ Outer.Limited A L 18 (-L) d s) ∨
  (m= -B ∧ n= -B ∧ Outer.Limited A L (-18) L d s) ∨
  (m= -A ∧ n=A ∧ Outer.Limited A L (-18) (-L) s d) ∨
  (m=A ∧ n= -A ∧ Outer.Limited A L 18 L s d) ∨
  (m= -B ∧ n=B ∧ Outer.Limited A L 18 (-L) s d) ∨
  (m=B ∧ n= -B ∧ Outer.Limited A L (-18) L s d)

end Queen75.Large
