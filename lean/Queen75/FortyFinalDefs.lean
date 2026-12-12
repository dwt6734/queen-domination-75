import Queen75.FortyPatterns
import Queen75.FortyK

/-!
# Arithmetic check for the last row and label lists in Part II.8

A binary square-root check precedes the row choices. When at most
two rows must be removed, keep the sum of the current list and test
the congruence modulo 150 before computing the energy bound.
-/
namespace Queen75.Forty
namespace Final

def norm (zs : List Nat) : Int :=
  Int.ofNat (2 * (zs.map fun z => z*z).sum)

/-- Search the half-open interval starting at lo and of width 2^k. -/
def root (n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | k+1, lo =>
    let m := lo + 2^k
    root n k (if m*m ≤ n then m else lo)

/-- Enumerate lists obtained by omitting r occurrences. The argument
s is the remaining sum. -/
def dropRows (check : List Int → Int → Bool) : Nat → List Int → Int → Bool
  | 0, ts, s => check ts s
  | r+1, ts, s => ts.all fun t => dropRows check r (ts.erase t) (s-t)

def terminal (zs ws : List Nat) (nz nw h sh u : Int) (ts : List Int) (s : Int) : Bool :=
  let a := 2*h-sh-u-s
  a%150 != 75 || decide (K nz nw h (Even.sq ts) sh s u (a/75) < 0) || deny zs ws ts h u

def rows (zs ws : List Nat) (nz nw h sh u : Int) (us : List Int) : Bool :=
  dropRows (terminal zs ws nz nw h sh u) (us.length-18) us us.sum

end Final

/-- True certifies exclusion. Inputs exceeding either size limit
return no certificate unless the arithmetic already rules them out. -/
def test (zs : List Nat) (h : Int) (hs : List Int) (ws : List Nat) (us : List Int) : Bool :=
  let nz := Final.norm zs
  let nw := Final.norm ws
  let v := 19*(nw-nz) + 20*(h*h)
  if v < 0 then true else if v%20 != 0 then true else
  let n := v.toNat / 20
  if 65536 ≤ n then false else
  let b := Final.root n 8 0
  if b*b != n then true else if 20 < us.length then false else
  Final.rows zs ws nz nw h hs.sum b us &&
    Final.rows zs ws nz nw h hs.sum (-(b:Int)) us

end Queen75.Forty
