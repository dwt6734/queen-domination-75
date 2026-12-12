import Queen75.RadiiData
import Queen75.Even

/-!
# Final energy check for a partial list of nineteen odd labels

Represent each possible column by its signed coordinate. If eighteen
labels are known, its first uncovered cell gives at most two candidates
for the last label. Keep only candidates that cover the whole column.
-/
namespace Queen75.Nineteen
open Queen75.Radii
open Queen75.Even (sq)
namespace Tail

/-- Include the origin only once when it occurs as a possible radius. -/
def positions (us : List Nat) : List Int :=
  us.map Int.ofNat ++ (us.filter (· != 0)).map (fun u : Nat => -(u:Int))

def hit (hs : List Int) (t : Int) (z : Nat) : Bool :=
  hs.contains (t-z) || hs.contains (t+z)

def fits (zs : List Nat) (hs : List Int) (t : Int) : Bool :=
  zs.all (hit hs t)

private def insertSize (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if y ≤ x then x::y::ys else y::insertSize x ys

/-- A threshold at the nineteenth largest magnitude gives the exact
sum of the largest nineteen squares, including ties. -/
def top (ts : List Int) : Int :=
  if ts.length == 19 then sq ts else
  let sizes := (ts.map Int.natAbs).foldr insertSize []
  let c : Int := Int.ofNat (sizes[18]?.getD 0)
  19*(c*c) + (ts.map fun x => max (x*x-c*c) 0).sum

def reject (base : Int) (ts : List Int) : Bool :=
  decide (ts.length < 19) || decide (base + top ts < 70300)

/-- Nothing further is needed for this column when the result is
none. A present but empty list rules it out for every last label. -/
def choices (zs : List Nat) (hs : List Int) (t : Int) : Option (List Int) :=
  match zs.find? (fun z => !hit hs t z) with
  | none => none
  | some z => some ([t-z,t+z].filter fun u => fits zs (u::hs) t)

def feasible (ps : List (Int × Option (List Int))) (u : Int) : List Int :=
  (ps.filter fun p => match p.2 with
    | none => true
    | some cs => cs.contains u).map Prod.fst

def one_more (base : Int) (zs : List Nat) (ts hs : List Int) : Bool :=
  let ps := ts.map fun t => (t,choices zs hs t)
  let us := ps.flatMap fun p => p.2.getD []
  us.all fun u => reject (base + u*u) (feasible ps u)

end Tail

/-- True certifies exclusion. A shorter partial list is undecided. -/
def finish (zs ks rs us : List Nat) (hs : List Int) : Bool :=
  let base := 2*sq (signs zs) + sq (signs ks) + sq (signs rs) + sq hs
  let ts := Tail.positions us
  if hs.length == 19 then Tail.reject base (ts.filter (Tail.fits zs hs))
  else if hs.length == 18 then Tail.one_more base zs ts hs
  else decide (19 < hs.length)

end Queen75.Nineteen
