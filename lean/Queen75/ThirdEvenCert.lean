import Queen75.ThirdBand
import Queen75.DoubleCert

/-!
# Part III, even centred columns. Integer certificates

Each witness concerns a pair of supersets of the two odd vacancy axes.
Its charges, lists and signed margin are checked by integer arithmetic.
The row axis has only nineteen even vacancies, so the loss of one
vacancy carries its own upper bound. The odd row vacancies have an
additional charge from their two intersections with each pair of even
columns.
-/
namespace Queen75.Third
open Queen75.Radii
open Queen75.Double (tot universe55 wght B)

def radii (a : Nat) : List Nat :=
  (List.range 10).map (fun i : Nat => a-18+2*i)

def lab (a l : Nat) : Bool := (l%2 == 0 && decide (l ≤ 18)) || l == 2*a-18

structure Trial extends Double.Cert where
  miss : Int

namespace Trial
def dt (c : Trial) (x : Nat) : Int := max 0 (c.ht - c.f x)
def dr (c : Trial) (x : Nat) : Int := max 0 (c.hr - c.f x - 2*(wght c.ws x : Int))

def base (c : Trial) (a : Nat) : Int :=
  tot c.u core + 2 * min (c.u 18) (c.u (2*a-18))

def checkXY (c : Trial) (a : Nat) : Bool :=
  (List.range 97).all (fun l => decide (c.v l ≤ c.bv l)) &&
  (List.range 49).all fun y =>
    (List.range (y+1)).all fun x =>
      ((radii a).contains x && (radii a).contains y) ||
      ((x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
       (!lab a (y-x) || !lab a (y+x) || decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y)))

def gain (c : Trial) (a : Nat) : Bool :=
  decide (2 * c.base a + 2 * tot c.f (signs (radii a)) +
    18 * (c.ht + c.hr) - tot c.dt c.xs - tot c.dr c.ys >
    2 * tot c.f universe55 + 38 * c.cost + (c.F:Int) + c.miss)

def check (c : Trial) (a : Nat) : Bool :=
  decide (c.ht ≤ (c.F:Int)) &&
  (radii a).all (fun x => decide (c.f x ≤ c.miss)) &&
  c.ws.all (fun t => (radii a).contains t.2.1) && c.gain a && c.checkXY a
end Trial

def odds (M : Nat) := (List.range (M/2 + 1)).map (fun i : Nat => 2*i+1)

def axisT (m M : Nat) := signs ((odds M).filter fun t => decide (m ≤ t))

def admits (a : Nat) (e : Int) (t : Nat) (r : Int) : Bool :=
  let ok := fun l : Int => (e == 0 || l != e) && decide (l.natAbs ≤ 18 ∨ l.natAbs = 2*a-18)
  ok (r-t) || ok (r+t)

def axisR (a m M : Nat) (e : Int) : List Int :=
  (signs (odds (75-a))).filter fun r => admits a e m r && admits a e M r

def alternatives (a : Nat) : List Int := [18, (2*a-18:Nat), -((2*a-18:Nat):Int)]

def works (cs : List Trial) (ts rs : List Int) : Bool :=
  decide (rs.length < 18) || cs.any (fun c => ts.all c.xs.contains && rs.all c.ys.contains)

/-- The initial test allows every signed label of the frame. If needed
it is repeated with one of three specified labels absent. -/
def covers (a : Nat) (cs : List Trial) : Bool :=
  (odds (73-a)).all fun M => (odds M).all fun m =>
    decide (M < m+16) || works cs (axisT m M) (axisR a m M 0) ||
      (alternatives a).all fun e => works cs (axisT m M) (axisR a m M e)

def Checked (a : Nat) : Prop :=
  ∃ cs : List Trial, (∀ c ∈ cs, c.check a = true) ∧ covers a cs = true

end Queen75.Third
