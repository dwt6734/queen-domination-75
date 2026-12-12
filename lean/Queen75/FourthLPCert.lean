import Queen75.FourthBand
import Queen75.DoubleCert
import Queen75.ThirdEvenCert

/-!
# Integral tests for the common diagonal list

Both even vacancy axes omit one point. Each omission has to be paid
for twice in different ways, through its coordinate and through lost
intersections. The two odd axes each have at least eighteen positions.
An extra position offsets the cost of a repeated line on that axis.
-/
namespace Queen75.FourthLP
open Queen75.Large
open Queen75.Double (tot universe55 wght B)
open Queen75.Radii (signs)

def lost (ws : List (Nat × Nat × Nat)) (z : Nat) : Nat :=
  (ws.map fun t => if t.2.1 == z then t.2.2 else 0).sum

structure Trial extends Double.Cert where
  miss : Int

def legal (k l x : Nat) : Bool := (x%2==0 && decide (x ≤ 16)) || x==k || x==l

def Trial.checkXY (c : Trial) (a k l : Nat) : Bool :=
  (List.range (2*(76-a)+1)).all (fun i => decide (c.v i ≤ c.bv i)) &&
  (List.range (76-a+1)).all fun y =>
    (List.range (y+1)).all fun x =>
      (x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
      (!legal k l (y-x) || !legal k l (y+x) ||
        decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y))

def Trial.gain (c : Trial) (a k l : Nat) : Bool :=
  decide (2*(tot c.u kernelLabels + c.u k + c.u l) + 2*tot c.f (Z a) +
    18*(c.ht+c.hr) - tot (c.deficit c.ht) c.xs - tot (c.deficit c.hr) c.ys >
    2*tot c.f universe55 + 38*c.cost + 2*c.miss)

def Trial.check (c : Trial) (a k l : Nat) : Bool :=
  decide ((c.F:Int) ≤ c.ht ∧ (c.F:Int) ≤ c.hr) &&
  (Z a).all (fun z => decide (c.f z.natAbs + (lost c.ws z.natAbs:Int) ≤ c.miss)) &&
  c.ws.all (fun t => (Z a).contains (t.2.1:Int)) &&
  c.gain a k l && c.checkXY a k l

def admits (e f : Int) (x r : Int) : Bool :=
  let hit := fun l : Int => decide (l.natAbs ≤ 16) || l == e || l == f
  hit (r-x) || hit (r+x)

def axisR (a m M : Nat) (e f : Int) : List Int :=
  (signs (Third.odds (75-a))).filter fun r => admits e f m r && admits e f M r

def works (cs : List Trial) (ts rs : List Int) (e f : Int) : Bool :=
  decide (rs.length < 18) || cs.any (fun c =>
    rs.all c.ys.contains && ts.all (fun t => c.xs.contains t ||
      decide ((rs.filter (admits e f t)).length < 18)))

def covers (a : Nat) (cs : List Trial) (e f : Int) : Bool :=
  (Third.odds (75-a)).all fun M => (Third.odds M).all fun m =>
    decide (M < m+16) || works cs (Third.axisT m M) (axisR a m M e f) e f

def Checked (a : Nat) (e f : Int) : Prop :=
  ∃ cs : List Trial, (∀ c ∈ cs, c.check a e.natAbs f.natAbs = true) ∧ covers a cs e f = true

end Queen75.FourthLP
