import Queen75.ThirdRegSpan

/-!
# Regular chains. Extended bounds for the same integer charges

Here the coordinate axes have the opposite parity from the even case.
The full set of eighteen opposite-parity rows is known up to one
translation. Testing both signs against the first-colour label frame
gives a superset of the possible opposite-parity columns.
-/
namespace Queen75.Third.Reg
open Queen75.Radii
open Queen75.Double (universe55)

def checkXY (c : Trial) (a : Nat) : Bool :=
  (List.range 111).all (fun l => decide (c.v l ≤ c.bv l)) &&
  (List.range 56).all fun y =>
    (List.range (y+1)).all fun x =>
      ((radii a).contains x && (radii a).contains y) ||
      ((x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
       (!lab a (y-x) || !lab a (y+x) || decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y)))

def check (c : Trial) (a : Nat) : Bool :=
  decide (c.ht ≤ (c.F:Int)) &&
  (radii a).all (fun x => decide (c.f x ≤ c.miss)) &&
  c.ws.all (fun t => (radii a).contains t.2.1) && c.gain a && checkXY c a

def vacancy (a : Nat) (rs : List Int) :=
  universe55.filter fun x => x%2 == 0 && decide (x.natAbs ≤ 74-a) &&
    rs.all (fun r => admits a 0 x.natAbs r)

def covers (c : Trial) (a : Nat) : Bool :=
  (List.range 41).all fun n =>
    let off := 2*(n:Int)-40
    let rs := (fullRows a 1).map (·+off)
    let ts := vacancy a rs
    decide (ts.length < 17) || (ts.all c.xs.contains && rs.all c.ys.contains)

def Checked (a : Nat) := ∃ c : Trial, check c a = true ∧ covers c a = true

end Queen75.Third.Reg
