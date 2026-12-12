import Queen75.UnequalObstructions
import Queen75.FourthLPResult

/-!
## Recentring the unequal profile

The parameter t records the absence of 8 from the oriented difference
list. Only in that case move the origin by (+1,-1) in oriented board
coordinates. Undo both reflections when computing the actual offsets.
-/
namespace Queen75.Unequal.Shift
open Queen75.Large Queen75.Four
set_option maxRecDepth 20000
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 60000000

def negate (f : Bool) (z : Int) := if f then -z else z
def dx (f t : Bool) (e : Int) := negate f (if t then e else 0)
def dy (t : Bool) (e : Int) := if t then -e else 0
def radius (t : Bool) (k c : Int) :=
  (2*k+20 + (if t then (if 0<c then 1 else -1) else 0)).toNat
def hole (t : Bool) (k c : Int) :=
  let A : Int := radius t k c
  if t then (if 0<c then A else 18-A) else 2*c
def xm (f t : Bool) (e k c : Int) := negate f (e * hole t k c)
def ym (t : Bool) (e k c : Int) := -(e * hole t k c)
def rawD (t : Bool) (c : Int) := dstrip c ++ (if t then [] else [8])
def rawS (t : Bool) (c : Int) := sstrip ++ (if t then [2*c+10,-(2*c+10)] else [])
def coord (f : Bool) (e a z : Int) := negate f (2*(e*z)) - a
def xt (f t : Bool) (e k c : Int) :=
  ((strip k).erase c).map (coord f e (dx f t e))
def yt (t : Bool) (e k c : Int) :=
  ((strip k).erase (-c)).map (coord false e (dy t e))
def dt (f t : Bool) (e c : Int) :=
  (if f then rawS t c else rawD t c).map (coord false e (dy t e - dx f t e))
def st (f t : Bool) (e c : Int) :=
  (if f then rawD t c else rawS t c).map (coord false e (dy t e + dx f t e))
def outside (l : List Int) := l.filter (fun z => !kernelLabels.contains z)
def perm (l m : List Int) :=
  decide l.Nodup && l.length == m.length && l.all m.contains

def special (a m n : Int) (l r : List Int) : Bool :=
  letI : Decidable (Outer.Special a m n l r) := by
    unfold Outer.Special Outer.ABC Outer.Cases
    infer_instance
  decide (Outer.Special a m n l r)

def test (f t : Bool) (e k c : Int) :=
  let a := radius t k c
  let m := xm f t e k c
  let n := ym t e k c
  let d := dt f t e c
  let s := st f t e c
  (if t then [23,25,27,29,31,33,35,37].contains a else bandEnds.contains a) &&
  perm (Z a) (m :: xt f t e k c) &&
  perm (Z a) (n :: yt t e k c) &&
  kernelLabels.all d.contains && kernelLabels.all s.contains &&
  special a m n (outside d) (outside s)

def tests (k : Int) :=
  [false,true].all fun f => [false,true].all fun t =>
    [1,-1].all fun e => [k+1,-k-10].all fun c => test f t e k c
end Queen75.Unequal.Shift
