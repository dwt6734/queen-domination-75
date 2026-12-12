import Queen75.ThirdMRows
import Queen75.ThirdMElim
import Queen75.ThirdMCheck

namespace Queen75.Third.M108
open Queen75.ZI Queen75.Even
set_option maxHeartbeats 5000000

def Scalar (x : List Int) : Prop :=
  ∃ g b : Int, x.sum = 10*g ∧ cube x - 3*g*sq x + 20*g^3 = 0 ∧
    numer g (ZI.H x 2) (ZI.H x 4) = denom g (ZI.H x 2) * b^2

private theorem modsum (x : List Int) (z : Int) (p : ∀ u ∈ x, u%4=z%4) :
    x.sum%4 = ((x.length:Int)*z)%4 := by
  induction x with
  | nil => simp
  | cons u x ih =>
    have := p u List.mem_cons_self
    have := ih (fun v hv => p v (List.mem_cons_of_mem _ hv))
    rw [List.length_cons,List.sum_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

private theorem even_sum (x : List Int) (p : ∀ u ∈ x, u%2=0) : x.sum%2=0 := by
  induction x with
  | nil => rfl
  | cons u x ih =>
    have := p u List.mem_cons_self
    have := ih (fun v hv => p v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons]
    omega

theorem scalar {x y t d s : List Int} (w : Pair108 x y t d s) : Scalar x := by
  have eq := equations w
  have a := eq.ep19
  have b := eq.eq19
  simp only [p19,q19,data,H_one] at a b
  have Y := even_sum y w.py
  have T := even_sum t w.pt
  let g := (y.sum-t.sum)/2
  have h : x.sum=10*g := by unfold g; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < x.length by rw [w.lx]; decide)
  have hx := modsum x z (fun u hu => w.modX _ hu _ hz)
  rw [w.lx] at hx
  have hp := w.px _ hz
  have nz : g ≠ 0 := by omega
  have h1 : (data x y t d s).x1 = 10*g := by simp [data,H_one,h]
  obtain ⟨c,e⟩ := eliminate eq h1 nz
  simp only [bx3,bx4,data] at c e
  refine ⟨g,4*E d 1-5*E s 1,h,?_,?_⟩
  · have m := H_mul2 x
    have n := H_mul3 x
    rw [h] at m n
    have p : 8 * (cube x - 3*g*sq x + 20*g^3) =
        24*(440*g^3 - 12*g*ZI.H x 2 + ZI.H x 3) +
        12*g*(24*ZI.H x 2 - 12*((10*g)^2 + sq x)) -
        (24*ZI.H x 3 - 4*((10*g)^3 + 3*(10*g)*sq x + 2*cube x)) := by int_ring
    rw [c,m,n] at p
    simp only [Int.sub_self,Int.mul_zero,Int.add_zero,Int.sub_zero] at p
    omega
  · apply Int.sub_eq_zero.mp
    rw [← Int.neg_eq_zero,← e]
    unfold numer denom
    int_ring

end Queen75.Third.M108
