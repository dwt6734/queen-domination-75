import Queen75.UnequalSingle
import Queen75.FourUniform
import Queen75.LargeSquare

/-! # Recentring the two 10 by 9 rectangles in the 9,11 split -/
namespace Queen75.Unequal
open Queen75.ZI Queen75.Large Queen75.Four Queen75.Third.M108

def congr (x : List Int) (a : Int) := ∀ z ∈ x, z%4 = a%4
def width (x : List Int) := ∀ a ∈ x, ∀ b ∈ x, a-b ≤ 74

structure Raw (r u x y d s f g : List Int) (a b : Int) : Prop where
  one : Single r y f g
  two : Single u x (f.map Neg.neg) g
  big : Cover r u d s
  small : Cover x y d s
  ld : d.length=9
  ls : s.length=11
  cx : congr x (a+2)
  cy : congr y (b+2)
  cr : congr r a
  cu : congr u b
  cd : congr d (b-a)
  cs : congr s (b+a)
  cf : congr f (b+2-a)
  cg : congr g (b+2+a)
  wr : width (r++x)
  wu : width (u++y)

theorem Single.mean {x y d s : List Int} (z : Single x y d s) :
    x.sum = 10*y.sum-5*(d.sum+s.sum) := by
  have h := z.eqp19
  simp only [p19,data,H_one,E_one] at h; omega

theorem negsum (x : List Int) : (x.map Neg.neg).sum = -x.sum := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem congr.total {x : List Int} {z : Int} (c : congr x z) :
    x.sum%4 = ((x.length:Int)*z)%4 := by
  induction x with
  | nil => simp
  | cons t x ih =>
    have := c t List.mem_cons_self
    have := ih (fun u h => c u (List.mem_cons_of_mem _ h))
    rw [List.length_cons,List.sum_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

variable {r u x y d s f g : List Int} {a b : Int}

theorem Raw.centres (w : Raw r u x y d s f g a b) :
    ∃ p q : Int, r.sum=10*p ∧ u.sum=10*q ∧ (p-a)%2=0 ∧ (q-b)%2=0 ∧ (p-a)%4=(q-b)%4 := by
  have h := w.one.mean
  have k := w.two.mean
  rw [negsum] at k
  have ct := w.cx.total
  have cv := w.cy.total
  have cf := w.cf.total
  have cg := w.cg.total
  rw [w.two.ly] at ct
  rw [w.one.ly] at cv
  rw [w.one.ld] at cf
  rw [w.one.ls] at cg
  refine ⟨y.sum-(f.sum+g.sum)/2,x.sum-(-f.sum+g.sum)/2,?_⟩
  omega

def half (x : List Int) (p : Int) := x.map fun t => (t-p)/2

theorem half.mem {x : List Int} {a p z : Int} (cx : congr x a) (hp : (p-a)%2=0) :
    z ∈ half x p ↔ 2*z+p ∈ x := by
  constructor
  · intro h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    have := cx t ht
    rwa [show 2*z+p=t by omega]
  · intro h
    exact List.mem_map.mpr ⟨_,h,by omega⟩

theorem half.nd {x : List Int} {a p : Int} (cx : congr x a)
    (hp : (p-a)%2=0) (nx : x.Nodup) : (half x p).Nodup := by
  induction x with
  | nil => exact List.nodup_nil
  | cons t x ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nx
    have c : congr x a := fun v h => cx v (List.mem_cons_of_mem _ h)
    have := cx t List.mem_cons_self
    apply List.nodup_cons.mpr
    exact ⟨fun h => hn (by have m := (half.mem c hp).mp h; exact (show 2*((t-p)/2)+p=t by omega) ▸ m),ih c nd⟩

theorem half.total {x : List Int} {a p : Int} (cx : congr x a) (hp : (p-a)%2=0) :
    2*(half x p).sum = x.sum-x.length*p := by
  induction x with
  | nil => simp [half]
  | cons t x ih =>
    have := cx t List.mem_cons_self
    have q := ih (fun v h => cx v (List.mem_cons_of_mem _ h))
    simp only [half,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,
      Int.one_mul] at q ⊢
    omega

theorem half.cover {r u d s : List Int} {a b p q : Int}
    (c : Cover r u d s) (cr : congr r a) (cu : congr u b)
    (hp : (p-a)%2=0) (hq : (q-b)%2=0) :
    Cover (half r p) (half u q) (half d (q-p)) (half s (q+p)) := by
  intro x hx y hy
  rcases c _ ((half.mem cr hp).mp hx) _ ((half.mem cu hq).mp hy) with hd|hs
  · left; exact List.mem_map.mpr ⟨_,hd,by omega⟩
  · right; exact List.mem_map.mpr ⟨_,hs,by omega⟩

end Queen75.Unequal
