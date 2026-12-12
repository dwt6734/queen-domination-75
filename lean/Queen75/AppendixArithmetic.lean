import Std

/-!
Small arithmetic exclusions in Appendix A. Variables use the paper's
half-labels, i.e. d = (x-y)/2 and s = (x+y)/2.
-/

namespace Queen75.Even

def referenceEnergy (a : Int) : Int := 148*(a*a)-2886*a+18278
def gap (a : Int) : Int := 16872 - 2*referenceEnergy a

/-- The linear and quadratic terms in the replacement cost. -/
theorem gap_identity (a : Int) :
    gap a = -148 * (2*(a*a)-39*a+133) := by
  simp only [gap,referenceEnergy,Int.mul_add,Int.mul_sub,Int.mul_assoc]
  omega

/-- Equation (6), and the two possibilities G=74(37 ± B) in A.5.2. -/
theorem no_exchange (a : Int) (ha : 1 ≤ a) (hb : a ≤ 19) :
    gap a ≠ 0 ∧ gap a ≠ 74*(37+(39-2*a)) ∧ gap a ≠ 74*(37-(39-2*a)) := by
  have h : (List.range 19).all (fun i =>
    let v := (i:Int)+1
    decide (gap v ≠ 0 ∧ gap v ≠ 74*(37+(39-2*v)) ∧
      gap v ≠ 74*(37-(39-2*v)))) = true := by decide +kernel
  have h' := List.all_eq_true.mp h (a-1).toNat (List.mem_range.mpr (by omega))
  simp only [show ((a-1).toNat:Int)+1 = a by omega,decide_eq_true_eq] at h'
  exact h'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem mod_square (f g : Nat) (hf : f < 37) (hg : g < 37)
    (he : ((g:Int)*g)%74 = ((f:Int)*f)%74) : g = f := by
  have h : (List.range 37).all (fun i => (List.range 37).all (fun j =>
    decide (((j:Int)*j)%74 = ((i:Int)*i)%74 → j = i))) = true := by
    decide +kernel
  have hi := List.all_eq_true.mp h f (List.mem_range.mpr hf)
  have hj := List.all_eq_true.mp hi g (List.mem_range.mpr hg)
  exact of_decide_eq_true hj he

/-- One list cannot realise (6) by two changes with fixed sum.
    Here 2f and 2g are the absolute differences before and after. -/
theorem two_changes (a : Int) (ha : 1 ≤ a) (hb : a ≤ 19)
    (f g : Nat) (hf : f < 37) (hg : g < 37) :
    gap a ≠ 2*((g:Int)*g-(f:Int)*f) := by
  intro h
  have hx := gap_identity a
  have he : ((g:Int)*g)%74 = ((f:Int)*f)%74 := by omega
  have := mod_square f g hf hg he
  subst g
  have := (no_exchange a ha hb).1
  omega

/-- Final divisibility obstruction of A.5.2. There is no restriction
    on a, u or v here. -/
theorem final_congruence (a u v : Int) :
    4*(u*u + u*v + v*v) ≠
      8436-referenceEnergy a + 3*(39-2*a)*(2*a-2) - 2*(39-2*a)*(39-2*a) := by
  simp only [referenceEnergy,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc]
  rw [Int.mul_comm a 2, Int.mul_comm a 39, Int.mul_left_comm a 2 a]
  omega

end Queen75.Even
