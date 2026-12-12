import Queen75.Eq19URows
import Queen75.Eq19UElim

/-! Odd residue of the obstruction at order four, and vanishing
third moments on both large axes. -/
namespace Queen75.Unequal
open ZI Poly

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {r u x y f g : List Int}

theorem major_moments (hp : Eqs (data r u x y f g)) (sr : r.sum=0) (su : u.sum=0) :
    cube r=0 ∧ cube u=0 ∧ Even.sq r = Even.sq u := by
  have a := hzr3 hp
  have b := hzu3 hp
  have c := hzu2 hp
  simp only [zr3,zu3,zu2,data] at a b c
  have h := H_mul2 r
  have k := H_mul2 u
  have i := H_mul3 r
  have j := H_mul3 u
  simp [sr,su] at h k i j
  omega

theorem sq_residue (z : Int) : z*z%4=z%2 := by
  rw [Int.mul_emod]
  have : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
  rcases this with q|q|q|q <;> rw [q] <;> omega

theorem parity_moments {xs : List Int} {p : Int} (hx : ∀ z ∈ xs, z%2=p%2) :
    xs.sum%2=(xs.length*p)%2 ∧ Even.sq xs%4=(xs.length*(p%2))%4 := by
  induction xs with
  | nil => simp [Even.sq]
  | cons z zs ih =>
    obtain ⟨hs,hq⟩ := ih (fun v hv => hx v (List.mem_cons_of_mem _ hv))
    have hz := hx z List.mem_cons_self
    have := sq_residue z
    simp only [List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      Even.sq,List.map_cons] at hq ⊢
    omega

private theorem parity_zero {f g r t y : Int} (fe : f%2=0) (ge : g%2=0)
    (te : t%2=0) (oe : (r+y)%2=1) (ys : f+g+2*y=0)
    (hl : -35*f^3*g-35*f*g^3-20*f*g*t+28*f*g*r=0) :
    f=0 ∨ g=0 := by
  let i := f/2
  let j := g/2
  have a : f=2*i := by omega
  have b : g=2*j := by omega
  have e : (-35*i*i-35*j*j-5*t+7*r)%2=1 := by
    have := sq_residue i
    have := sq_residue j
    rw [show -35*i*i-35*j*j-5*t+7*r = -35*(i*i)-35*(j*j)-5*t+7*r by int_ring]
    omega
  have q : (f*g)*(4*(-35*i*i-35*j*j-5*t+7*r)) = 0 := by
    rw [← hl,a,b]
    int_ring
  rcases Int.mul_eq_zero.mp q with h|h
  · exact Int.mul_eq_zero.mp h
  · omega

theorem zero_label_sum {p : Int} (hp : Eqs (data r u x y f g))
    (a : Single r y f g) (sr : r.sum=0)
    (pr : ∀ t ∈ r, t%2=p%2) (py : ∀ t ∈ y, t%2=(p+1)%2)
    (pf : ∀ t ∈ f, t%2=1) (pg : ∀ t ∈ g, t%2=1) :
    E f 1=0 ∨ E g 1=0 := by
  have z := hzy1 hp
  have l := hzL hp
  simp only [zL,zy1,data,H_one] at z l
  obtain ⟨h₁,h₂⟩ := parity_moments (p:=1) pg
  have h₃ := (parity_moments (p:=1) pf).1
  have h₄ := (parity_moments py).1
  have h₅ := (parity_moments pr).2
  rw [a.ls] at h₁ h₂
  rw [a.ld] at h₃
  rw [a.ly] at h₄
  rw [a.lx] at h₅
  have h₆ := H_mul2 r
  simp [sr] at h₆
  have h₇ := E_mul2 g
  have h₈ := sq_residue g.sum
  rw [show g.sum^2 = g.sum*g.sum by int_ring] at h₇
  apply parity_zero _ _ _ _ z l
  · rw [E_one]; omega
  · rw [E_one]; omega
  · omega
  · omega

end Queen75.Unequal
