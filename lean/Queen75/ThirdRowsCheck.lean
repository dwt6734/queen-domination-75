import Queen75.ThirdRowsDef

/-!
# Part III. A small edge test for the two translated progressions

The outer column meets four positive rows. Each gives a choice of
a difference or a sum. Either choice brings its negative, and zero is
also required. For each of the sixteen resulting lists we test the
square and then the possible rows of the short rectangle. We need
only a superset of these rows, so duplicate entries need no removal.
-/
namespace Queen75.Third.RowTest
open Queen75.Imbalance

def pack (a b c d : Int) := [0,a,b,c,d,-a,-b,-c,-d]

def reach (k : List Int) (x y : Int) := k.contains (y-x) || k.contains (y+x)

def candidates (A g : Int) (k : List Int) :=
  let x := A+g
  let ws := chain (A-g) g
  (k.map (·+x) ++ k.map (·-x)).filter (fun y =>
    ws.all (fun t => reach k (t+2*g) y && reach k (t-2*g) y))

def test (A g : Int) (k : List Int) : Bool :=
  let ws := chain (A-g) g
  decide k.Nodup &&
    (!(ws.all (fun x => ws.all (fun y => reach k x y))) ||
      decide ((candidates A g k).length < 8) ||
      (k == smallLabels g && (candidates A g k).all (fullRows A g).contains))

def check (A g : Int) : Bool :=
  let b := A-g
  [4*g, 2*b-4*g].all (fun i =>
    [8*g, 2*b-8*g].all (fun j =>
      [12*g, 2*b-12*g].all (fun k =>
        [16*g, 2*b-16*g].all (fun l => test A g (pack i j k l)))))

def cases : List (Int × Int) :=
  [(19,1),(21,1),(23,1),(25,1),(27,1),(29,1),(31,1),(33,1),(35,1),(37,1),
    (29,3),(31,3),(35,3),(37,3)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checked : cases.all (fun p => check p.1 p.2) = true := by decide +kernel

end Queen75.Third.RowTest
