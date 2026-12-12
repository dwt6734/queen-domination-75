import Queen75.OddCert

namespace Queen75.OddLP
open Queen75.Large
open Queen75.FourthLP (Trial valid Mark)

def delivered (a : Nat) (ms : List Mark) : Prop :=
  ∃ c : Trial, valid c a = true ∧
    ms.all (fun z => gain c a z.1 z.1 z.2.1 z.2.2) = true

def pool (a : Nat) := (evens (75-a)).filter fun t => decide (18 ≤ t.natAbs)

def allMarks (a : Nat) (ms : List Mark) : Bool :=
  [a,a-18].all fun n => (pool a).all fun x => (pool a).all fun y =>
    decide (x.natAbs < y.natAbs ∨ x.natAbs > y.natAbs+4 ∨
      (n=a-18 ∧ x.natAbs > 73-a)) ||
    ms.contains ((n:Int),x,y) ||
    (x.natAbs == y.natAbs+4 && ms.contains ((n:Int),x,-y))

def Complete (a : Nat) : Prop :=
  ∃ l : List (List Mark), (∀ ms ∈ l, delivered a ms) ∧ allMarks a l.flatten = true

end Queen75.OddLP

