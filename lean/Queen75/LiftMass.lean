import Queen75.RadiiData
import Queen75.Even

/-!
# A square-sum bound from a list of candidate radii

For ascending radii the chosen threshold is the ninth largest,
including multiplicities. The inequality is valid for any order.
Zero and duplicate candidate radii may overcount the available slots
but cannot invalidate the bound.
-/
namespace Queen75.Lift
open Queen75.Radii (signs)
open Queen75.Even (sq extraction perm_sum)

def mass (rs : List Nat) : Int :=
  let c : Int := Int.ofNat (rs.reverse[8]?.getD 0)
  18*(c*c) + 2*(rs.map fun r : Nat => max ((r:Int)*r-c*c) 0).sum

private theorem count_tail (l : List Int) (c : Int) :
    sq l ≤ (l.length:Int)*(c*c) + (l.map fun x => max (x*x-c*c) 0).sum := by
  induction l with
  | nil => simp [sq]
  | cons x l ih =>
    change x*x + sq l ≤ _
    rw [List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,List.map_cons,List.sum_cons]
    have := Int.le_max_left (x*x-c*c) 0
    omega

private theorem nonneg_tail (l : List Int) (c : Int) :
    0 ≤ (l.map fun x => max (x*x-c*c) 0).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons]
    have := Int.le_max_right (x*x-c*c) 0
    omega

private theorem sum_append (xs ys : List Int) :
    (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

private theorem signed_tail (rs : List Nat) (c : Int) :
    ((signs rs).map fun x => max (x*x-c*c) 0).sum =
      2*(rs.map fun r : Nat => max ((r:Int)*r-c*c) 0).sum := by
  simp only [signs,List.map_append,List.map_map,Function.comp_def,sum_append,
    Int.neg_mul_neg]
  exact (show ∀ x : Int, x+x=2*x by intro x; omega) _

theorem mass_bound {W : List Int} {rs : List Nat}
    (nw : W.Nodup) (lw : W.length=18) (sub : ∀ w ∈ W, w.natAbs ∈ rs) :
    9 ≤ rs.length ∧ sq W ≤ mass rs := by
  have incl : W ⊆ signs rs := by
    intro w hw
    have hm := sub _ hw
    apply List.mem_append.mpr
    rcases (Int.natAbs_eq_iff.mp (show w.natAbs=w.natAbs from rfl)) with e|e
    · exact .inl (List.mem_map.mpr ⟨_,hm,e.symm⟩)
    · exact .inr (List.mem_map.mpr ⟨_,hm,e.symm⟩)
  obtain ⟨r,p⟩ := extraction _ _ nw incl
  constructor
  · have := p.length_eq
    simp only [signs,List.length_append,List.length_map,lw] at this
    omega
  suffices ∀ c : Int, sq W ≤ 18*(c*c) +
      2*(rs.map fun a : Nat => max ((a:Int)*a-c*c) 0).sum from this _
  intro c
  have t := count_tail W c
  rw [lw] at t
  have nn := nonneg_tail r c
  have pm := perm_sum (p.map (fun x => max (x*x-c*c) 0))
  rw [List.map_append,sum_append,signed_tail] at pm
  omega

end Queen75.Lift
