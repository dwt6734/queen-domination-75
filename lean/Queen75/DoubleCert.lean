import Queen75.DoubleWeight
import Queen75.DoubleWidth

/-!
# Integral certificates for a pair of twenty-line axes

The packed fields specify functions on natural numbers. No uniqueness or
maximum digit bound is needed for soundness. A single certificate may
cover several different values of the maximum radius.
-/
namespace Queen75.Double
open Queen75.Radii

structure Cert where
  xs : List Int
  ys : List Int
  F : Nat
  A : Nat
  U : Nat
  V : Nat
  cost : Int
  ht : Int
  hr : Int
  ws : List (Nat × Nat × Nat)

namespace Cert
def digit (n i : Nat) := (n >>> (32*i)) % 4294967296
def f (c : Cert) (x : Nat) : Int := (min c.F (digit c.A x) : Nat)
def u (c : Cert) (l : Nat) : Int := (digit c.U l : Int) - 1000000000
def v (c : Cert) (l : Nat) : Int := (B c.ws l : Int) - c.cost

def bv (c : Cert) (l : Nat) : Int := (digit c.V l : Int) - c.cost

def deficit (c : Cert) (h : Int) (x : Nat) : Int :=
  max 0 (h - c.f x - (wght c.ws x : Int))

def checkXY (c : Cert) (zs ks : List Nat) : Bool :=
  (List.range 111).all (fun l => decide (c.v l ≤ c.bv l)) &&
  (List.range 56).all fun y => zs.contains y ||
    (List.range (y+1)).all fun x => zs.contains x ||
      ((x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
       (!(0::ks).contains (y-x) || !(0::ks).contains (y+x) ||
           decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y)))

def gain (c : Cert) (zs ks : List Nat) : Bool :=
  decide (2 * tot c.u (0::signs ks) + 2 * tot c.f (signs zs) +
    17 * (c.ht + c.hr) - tot (c.deficit c.ht) c.xs - tot (c.deficit c.hr) c.ys >
    2 * tot c.f universe55 + 38 * c.cost)

def check (c : Cert) (zs ks : List Nat) : Bool :=
  decide ((c.F:Int) ≤ c.ht) && decide ((c.F:Int) ≤ c.hr) &&
  c.ws.all (fun t => zs.contains t.2.1) && c.gain zs ks && c.checkXY zs ks

theorem bounds (c : Cert) (x : Nat) : 0 ≤ c.f x ∧ c.f x ≤ (c.F:Int) := by
  unfold f
  omega

theorem checked (c : Cert) {zs ks : List Nat} (ok : c.checkXY zs ks)
    (x : Nat) (_ : x ≤ 55) (y : Nat) (hy : y ≤ 55) (h : x ≤ y)
    (hx : x ∉ zs) (hy' : y ∉ zs) :
    (y-x ∈ 0::ks → y+x ∈ 0::ks → c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y) ∧
    (x%2 ≠ y%2 → c.v (y-x) + c.v (y+x) ≤ c.f x + c.f y) := by
  obtain ⟨hv,ok⟩ := Bool.and_eq_true_iff.mp ok
  have v1 := of_decide_eq_true (List.all_eq_true.mp hv (y-x) (List.mem_range.mpr (by omega)))
  have v2 := of_decide_eq_true (List.all_eq_true.mp hv (y+x) (List.mem_range.mpr (by omega)))
  have hc := List.all_eq_true.mp ok y (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,List.contains_iff_mem,hy',false_or] at hc
  have hc := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,List.contains_iff_mem,hx,false_or] at hc
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem] at hc
  exact ⟨fun h1 h2 => hc.2.resolve_left (by simp [h1,h2]),fun h => by have := hc.1.resolve_left h; omega⟩
end Cert
end Queen75.Double
