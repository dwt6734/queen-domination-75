import Queen75.Eq19UData
import Queen75.UnequalSingle

/-! The same 10 by 9 interpolation rows are used twice. In the
second test transposition reverses all difference labels. -/
namespace Queen75.Unequal
open ZI

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem centered_rows {r u x y f g : List Int} (a : Single r y f g)
    (b : Single u x (f.map Neg.neg) g) (sr : r.sum=0) (su : u.sum=0) :
    Poly.Eqs (Poly.data r u x y f g) := by
  have hr : H r 1 = 0 := (H_one r).trans sr
  have hu : H u 1 = 0 := (H_one u).trans su
  constructor
  · have e := a.eqp19
    simp only [Third.M108.p19,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p19,Poly.data]
    rw [← e]
  · have e := b.eqp19
    simp only [Third.M108.p19,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q19,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp28
    simp only [Third.M108.p28,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p28,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp29
    simp only [Third.M108.p29,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p29,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp28
    simp only [Third.M108.p28,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q28,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp29
    simp only [Third.M108.p29,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q29,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp37
    simp only [Third.M108.p37,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p37,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp38
    simp only [Third.M108.p38,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p38,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp39
    simp only [Third.M108.p39,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p39,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp37
    simp only [Third.M108.p37,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q37,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp38
    simp only [Third.M108.p38,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q38,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp39
    simp only [Third.M108.p39,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q39,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp46
    simp only [Third.M108.p46,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p46,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp47
    simp only [Third.M108.p47,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p47,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp48
    simp only [Third.M108.p48,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p48,Poly.data]
    rw [← e]
    int_ring
  · have e := a.eqp49
    simp only [Third.M108.p49,Third.M108.data,hr,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.p49,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp46
    simp only [Third.M108.p46,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q46,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp47
    simp only [Third.M108.p47,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q47,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp48
    simp only [Third.M108.p48,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q48,Poly.data]
    rw [← e]
    int_ring
  · have e := b.eqp49
    simp only [Third.M108.p49,Third.M108.data,hu,E_neg,Int.zero_mul,Int.mul_zero,
      Int.add_zero,Int.zero_add] at e
    simp only [Poly.q49,Poly.data]
    rw [← e]
    int_ring
end Queen75.Unequal
