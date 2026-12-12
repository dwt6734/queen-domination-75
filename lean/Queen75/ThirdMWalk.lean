import Queen75.ThirdMScalar
import Queen75.LargeSquare

namespace Queen75.Third.M108
open Queen75.ZI Queen75.Even
set_option maxHeartbeats 3000000

theorem Scalar.perm {x y : List Int} (h : Scalar x) (p : x.Perm y) : Scalar y := by
  obtain ⟨g,b,hg,c,e⟩ := h
  have e1 := perm_sum p
  have e2 : sq x = sq y := perm_sum (p.map _)
  have e3 : cube x = cube y := perm_sum (p.map _)
  have e4 : fourth x = fourth y := perm_sum (p.map _)
  have a := H_mul2 x
  have k := H_mul4 x
  rw [e1,e2,← H_mul2 y] at a
  rw [e1,e2,e3,e4,← H_mul4 y] at k
  rw [show ZI.H x 2 = ZI.H y 2 by omega,show ZI.H x 4 = ZI.H y 4 by omega] at e
  rw [e3,e2] at c
  exact ⟨g,b,e1.symm.trans hg,c,e⟩

theorem Scalar.neg {x : List Int} (h : Scalar x) : Scalar (x.map Neg.neg) := by
  have aux (l : List Int) : (l.map Neg.neg).sum = -l.sum ∧
      cube (l.map Neg.neg) = -cube l ∧ sq (l.map Neg.neg) = sq l := by
    induction l with
    | nil => decide
    | cons u l ih =>
      simp only [cube,sq,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih.1,ih.2.1,ih.2.2]
      exact ⟨by omega,by int_ring,by int_ring⟩
  obtain ⟨g,b,m,c,e⟩ := h
  obtain ⟨e1,e3,e2⟩ := aux x
  refine ⟨-g,b,by omega,?_,?_⟩
  · rw [e3,e2,← Int.neg_eq_zero,← c]
    int_ring
  · rw [negH,negH,show (-1:Int)^2=1 by decide,show (-1:Int)^4=1 by decide,
        Int.one_mul,Int.one_mul,show numer (-g) (ZI.H x 2) (ZI.H x 4) = numer g (ZI.H x 2)
          (ZI.H x 4) by unfold numer; int_ring, e]
    unfold denom; int_ring

theorem marked {n d b : Int} (e : n = d*b^2) :
    n%d=0 ∧ 0 ≤ n/d ∧ (n/d)%3 ≠ 2 := by
  subst n
  refine ⟨Int.mul_emod_right _ _,?_⟩
  by_cases h : d = 0
  · rw [h,Int.ediv_zero]; decide
  rw [Int.mul_ediv_cancel_left _ h,show b^2=b*b by int_ring,Int.mul_emod]
  have b0 : 0 ≤ b*b := by
    by_cases h : 0 ≤ b
    · exact Int.mul_nonneg h h
    · rw [show b*b=(-b)*(-b) by int_ring]
      exact Int.mul_nonneg (by omega) (by omega)
  refine ⟨b0,?_⟩
  rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with u|u|u <;> rw [u] <;> decide
theorem Scalar.test {x : List Int} (h : Scalar x) (ok : passes x = true) : x ∈ models := by
  obtain ⟨g,b,m,c,e⟩ := h
  have a : (x.sum^2 + sq x)/2 = ZI.H x 2 := by have := H_mul2 x; omega
  have k : (x.sum^4 + 6*x.sum^2*sq x + 3*(sq x)^2 + 8*x.sum*cube x + 6*fourth x)/24 =
      ZI.H x 4 := by rw [← H_mul4 x]; exact Int.mul_ediv_cancel_left _ (by decide)
  obtain ⟨r,p,q⟩ := marked e
  simp only [passes,show x.sum/10 = g by omega,show x.sum%10=0 by omega,
    c,a,k,r,p,q,Int.not_lt.mpr p,decide_false,Bool.false_or,bne_self_eq_false,
    beq_eq_false_iff_ne.mpr q,List.contains_iff_mem] at ok
  exact ok

theorem walk_sound {xs ys : List Int} (sub : xs.Sublist ys) (acc : List Int)
    (ok : walk ys xs.length acc = true) : passes (xs.reverse ++ acc) = true := by
  induction sub generalizing acc with
  | slnil => exact ok
  | @cons u v x h ih =>
    cases u with
    | nil => simpa [walk] using ok
    | cons a u =>
      have sz := h.length_le
      simp only [List.length_cons] at sz ok
      rw [walk,if_neg (by omega)] at ok
      exact ih acc (Bool.and_eq_true_iff.mp ok).2
  | @cons₂ u v x h ih =>
    have sz := h.length_le
    rw [List.length_cons,walk,if_neg (by omega)] at ok
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (x::acc) (Bool.and_eq_true_iff.mp ok).1

private theorem inside (z : Int) (h : -37 ≤ z ∧ z ≤ 37) (p : z%4=1) :
    z ∈ domain := by
  simp only [domain,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem to_model (test : walk domain.reverse 10 [] = true)
    {x : List Int} (nd : x.Nodup) (l : x.length = 10) (u : x ⊆ domain)
    (a : Scalar x) : ∃ ys ∈ models, x.Perm ys := by
  let ys := domain.filter x.contains
  have sub : ys.Sublist domain := List.filter_sublist
  have n : ys.Nodup := (show domain.Nodup by decide).sublist sub
  have i : ys ⊆ x := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have j : x ⊆ ys := fun _ h => List.mem_filter.mpr ⟨u h,List.contains_iff_mem.mpr h⟩
  have p := Large.perm_of_subset nd j (by
    have := size_subset nd j
    have := size_subset n i
    omega)
  have sz : ys.reverse.length = 10 := by rw [List.length_reverse,← p.length_eq,l]
  have ok := walk_sound sub.reverse [] (by rw [sz]; exact test)
  rw [List.reverse_reverse,List.append_nil] at ok
  exact ⟨ys,(a.perm p).test ok,p⟩

theorem normalized (test : walk domain.reverse 10 [] = true)
    {x y t d s : List Int} (w : Pair108 x y t d s) :
    ∃ zs ∈ models, x.Perm zs ∨ (x.map Neg.neg).Perm zs := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < x.length by rw [w.lx]; decide)
  have p := w.px _ hz
  by_cases m : z%4 = 1
  · have u : x ⊆ domain := fun v hv => inside v (w.bx _ hv) ((w.modX _ hv _ hz).trans m)
    obtain ⟨ys,b,h⟩ := to_model test w.nx w.lx u (scalar w)
    exact ⟨ys,b,.inl h⟩
  · have nd : (x.map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact w.nx.imp (by intro u v h; change -u ≠ -v; omega)
    have u : x.map Neg.neg ⊆ domain := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      have := w.bx _ ha
      have := w.modX _ ha _ hz
      exact inside _ (by omega) (by omega)
    obtain ⟨ys,b,h⟩ := to_model test nd (by rw [List.length_map,w.lx]) u (scalar w).neg
    exact ⟨ys,b,.inr h⟩

end Queen75.Third.M108
