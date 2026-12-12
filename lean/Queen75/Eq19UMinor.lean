import Queen75.Eq19UTable
import Queen75.UnequalModelComplete
import Queen75.UnequalCentred

/-! Normalizing either small axis by reflection and comparing it
with the recovered model. -/
namespace Queen75.Unequal
open ZI Even

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem sq_zero (v : Int) : 0≤v*v := by
  by_cases p : 0≤v
  · exact Int.mul_nonneg p p
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sq_ge (xs : List Int) : 0≤sq xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih => exact Int.add_nonneg (sq_zero x) ih

private theorem fourth_bounds {xs : List Int} (b : ∀ z ∈ xs, z.natAbs ≤ 37) :
    0 ≤ fourth xs ∧ fourth xs ≤ xs.length*37^4 := by
  induction xs with
  | nil => simp [fourth]
  | cons x xs ih =>
    have h := ih (fun z hz => b z (List.mem_cons_of_mem _ hz))
    have p := b x List.mem_cons_self
    have q : x*x ≤ 37*37 := by
      have l : (x.natAbs:Int) ≤ 37 := by omega
      have := Int.mul_le_mul_of_nonneg_left l (show 0 ≤ (x.natAbs:Int) by omega)
      have := Int.mul_le_mul_of_nonneg_right l (show (0:Int) ≤ 37 by omega)
      rw [← Int.natAbs_mul_self]
      omega
    have := Int.mul_le_mul_of_nonneg_left q (sq_zero x)
    have := Int.mul_le_mul_of_nonneg_right q (show (0:Int) ≤ 37*37 by decide)
    have := sq_zero (x*x)
    rw [show fourth (x::xs)=x^4+fourth xs by rfl,
      show x^4=x*x*(x*x) by int_ring,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

theorem linear_bounds {xs : List Int} {l u : Int} (b : ∀ z ∈ xs, l ≤ z ∧ z ≤ u) :
    xs.length*l ≤ xs.sum ∧ xs.sum ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun z hz => b z (List.mem_cons_of_mem _ hz))
    have p := b x List.mem_cons_self
    rw [List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.add_mul,
      Int.one_mul,Int.one_mul]
    omega

structure Minor (x : List Int) : Prop where
  nx : x.Nodup
  lx : x.length=9
  px : ∀ z ∈ x, z%2=x.sum%2
  bx : ∀ z ∈ x, z.natAbs ≤ 37

variable {x r : List Int} {m : Bool} {R W : Int}

theorem minor_of_width {p : Int}
    (nx : x.Nodup) (lx : x.length=9) (lr : r.length=10) (sr : r.sum=0)
    (wx : ∀ i ∈ r++x, ∀ j ∈ r++x, i-j≤37)
    (px : ∀ z ∈ x, z%2=p%2) :
    Minor x ∧ x.sum%2=p%2 := by
  have q := (parity_moments px).1
  rw [lx] at q
  refine ⟨⟨nx,lx,?_,?_⟩,by omega⟩
  · intro z hz
    have := px z hz
    omega
  · intro z hz
    have t : z ∈ r++x := List.mem_append_right _ hz
    have h : ∀ v ∈ r, z-37 ≤ v ∧ v ≤ z+37 := by
      intro v hv
      have u : v ∈ r++x := List.mem_append_left _ hv
      have := wx z t v u
      have := wx v u z t
      omega
    have v := linear_bounds h
    rw [sr,lr] at v
    omega

theorem Minor.hbound (a : Minor x) : x.sum.natAbs≤333 := by
  have h : ∀ v ∈ x, -37 ≤ v ∧ v ≤ 37 := by
    intro v hv
    have := a.bx v hv
    omega
  have t := linear_bounds h
  rw [a.lx] at t
  omega

theorem Minor.flip (a : Minor x) : Minor (x.map Neg.neg) := by
  have n : (x.map Neg.neg).Nodup := by
    have b := a.nx
    clear a
    induction x with
    | nil => exact List.nodup_nil
    | cons v x ih =>
      obtain ⟨h,k⟩ := List.nodup_cons.mp b
      apply List.nodup_cons.mpr
      exact ⟨fun m => by obtain ⟨y,hy,e⟩ := List.mem_map.mp m; exact h (by rwa [show v=y by omega]),ih k⟩
  refine ⟨n,by rw [List.length_map,a.lx],?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have := a.px y hy
    rw [negsum]; omega
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have := a.bx y hy
    omega

theorem Minor.fourth (a : Minor x) : 0≤ZI.fourth x ∧ ZI.fourth x≤9*37^4 := by
  have := fourth_bounds a.bx
  rw [a.lx] at this
  exact this

theorem Power.flip (a : Power m R W x) : Power m R W (x.map Neg.neg) := by
  have q : sq (x.map Neg.neg) = sq x := by
    have e (z : Int) : -z * -z = z*z := by int_ring
    simp [sq,List.map_map,Function.comp_def,e]
  have c : cube (x.map Neg.neg) = -cube x := by
    clear a q
    induction x with
    | nil => simp [cube]
    | cons z x ih =>
      rw [List.map_cons,show cube (-z::x.map Neg.neg) = (-z)^3 + cube (x.map Neg.neg) by rfl,
        show cube (z::x) = z^3+cube x by rfl,ih]
      int_ring
  have l : fourth (x.map Neg.neg) = fourth x := by
    clear a q c
    induction x with
    | nil => rfl
    | cons z x ih =>
      rw [List.map_cons,show fourth (-z::x.map Neg.neg) = (-z)^4 + fourth (x.map Neg.neg) by rfl,
        show fourth (z::x) = z^4+fourth x by rfl,ih]
      int_ring
  have e : (-x.sum)^2=x.sum^2 := by int_ring
  constructor
  · rw [q,a.two,negsum,minor2,minor2,e]
  · rw [c,Int.mul_neg,a.three,negsum]
    cases m <;> simp [minor3] <;> int_ring
  · rw [l,a.four,negsum,minor4,minor4,e]

theorem negative_perm {xs ys : List Int} (a : (xs.map Neg.neg).Perm ys) :
    xs.Perm (reflect ys) := by
  have h : xs.Perm (ys.map Neg.neg) := by
    simpa [List.map_map,Function.comp_def] using a.map Neg.neg
  exact h.trans (List.reverse_perm _).symm

theorem reflect_twice (x : List Int) : reflect (reflect x)=x := by
  simp [reflect,List.map_reverse,List.map_map,Function.comp_def]

end Queen75.Unequal
