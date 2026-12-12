import Queen75.FortyConfiguration

/-!
# Packed local tests on the two remaining axes

A bit in position z+112 denotes a label or a row z. Both signs are
queried simultaneously by shifting the label mask. Only the positive
odd column radii up to 37 are used. The two possible extreme axes
give separate lists of candidates.
-/
namespace Queen75.Forty
namespace Extreme

def readBit (v i : Nat) := (v >>> i) % 2 == 1

def slot (x : Int) := (x+112).toNat

def pack (ds : List Int) := ds.foldr (fun x m => (1 <<< slot x) ||| m) 0

def pool := (List.range 19).map fun i => 2*i+1

def rows := (List.range 74).map fun i : Nat => (2*(i:Int)-73)

def maxima := (List.range 28).map fun i => 2*i+19

def covers (v w : Nat) := (v <<< w) ||| (v >>> w)

def jointly (v : Nat) (ws : List Nat) :=
  ws.foldr (fun w m => covers v w &&& m) (2^225-1)

def allowed (v : Nat) (ws : List Nat) :=
  let m := jointly v ws
  rows.filter fun t => readBit m (slot t)

/-- Select k entries in order, stopping once too few entries remain. -/
def pickN (k : Nat) : List Nat → List (List Nat)
  | [] => if k == 0 then [[]] else []
  | x::xs =>
    if xs.length+1 < k then []
    else if k == 0 then [[]]
    else ((pickN (k-1) xs).map (x::·)) ++ pickN k xs

/-- The extreme row t forces w=|t-l| for each radius. -/
def atRow (v nv m : Nat) (t : Int) :=
  let mask := (v >>> slot t) ||| (nv >>> slot (-t))
  pool.filter fun w => decide (w ≤ m) && readBit mask w

/-- When the extreme column is strictly larger in magnitude than
every row, each nonzero label gives just one possible row. -/
def atColumn (H : List Int) (v m : Nat) :=
  let ts := (H.erase 0).map (fun x : Int => if x < 0 then x+m else x-m)
  let mask := pack ts
  pool.filter fun w => decide (w ≤ m) && ((covers v w &&& mask) == mask)

def batch (v : Nat) (cs : List Nat) : List (List Nat × List Int) :=
  (pickN 10 cs).flatMap fun ws =>
    let us := allowed v ws
    if 18 ≤ us.length then [(ws,us)] else []

end Extreme
open Extreme

def opts (H : List Int) : List (List Nat × List Int) :=
  let v := pack H
  let nv := pack (H.map Neg.neg)
  maxima.flatMap fun m =>
    batch v (atRow v nv m m) ++ batch v (atRow v nv m (-(m:Int))) ++
    (if m ≤ 37 then batch v (atColumn H v m) else [])

end Queen75.Forty
