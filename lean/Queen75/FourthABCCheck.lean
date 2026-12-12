import Queen75.FourthABCCert

namespace Queen75.FourthLP
open Queen75.Large

def valid (c : Trial) (a : Nat) : Bool :=
  decide ((c.F:Int) ≤ c.ht ∧ (c.F:Int) ≤ c.hr) &&
  c.ws.all (fun t => (Z a).contains (t.2.1:Int)) &&
  ((List.range (2*(76-a)+1)).all (fun i => decide (c.v i ≤ c.bv i)) &&
   (List.range (76-a+1)).all fun y =>
    (List.range (y+1)).all fun x =>
      (x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
      decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y))

abbrev Mark := Int × Int × Int

def delivered (a : Nat) (ms : List Mark) : Prop :=
  ∃ c : Trial, valid c a = true ∧
    ms.all (fun z => gain c a z.1 z.1 z.2.1 z.2.2) = true

def pool (a : Nat) := (Radii.signs (Third.odds (75-a))).filter fun t => decide (17 ≤ t.natAbs)

def allMarks (a : Nat) (ms : List Mark) : Bool :=
  [a,a-18].all fun n => (pool a).all fun x => (pool a).all fun y =>
    decide (x.natAbs < y.natAbs ∨ x.natAbs > y.natAbs+4 ∨
      (n=a-18 ∧ x.natAbs > 73-a)) ||
    ms.contains ((n:Int),x,y) ||
    (x.natAbs == y.natAbs+4 && ms.contains ((n:Int),x,-y))

def Complete (a : Nat) : Prop :=
  ∃ l : List (List Mark), (∀ ms ∈ l, delivered a ms) ∧ allMarks a l.flatten = true

end Queen75.FourthLP

