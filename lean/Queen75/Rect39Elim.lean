import Queen75.Rect39Moments
import Queen75.FullQuartic

/-!
# Elimination with a vacant origin

Use integral board rows without shifting by the potentially fractional
mean of Y. In the notation of the paper, s is the sum of Y, d the
sum of H, and C=d-s. Here t already includes the square of the
column sum. The extra label e disappears in the linear combination.
-/
namespace Queen75.Rect39
open Queen75.ZI Queen75.Imbalance Queen75.Even
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem eliminate (x t s y w d h u e : Int)
    (p : small2 x s y d = 0)
    (q : small2 t s y s = 0)
    (r : joined2 (x+t) (d-e+s) (h-e*e+y) (d+s) (h+y) = 0)
    (a : small3 x s y w d h u = 0)
    (b : small3 t s y w s y w = 0)
    (c : joined3 (x+t) (d-e+s) (h-e*e+y) (u-e^3+w) (d+s) (h+y) (u+w) = 0)
    (ne : d-s ≠ 0) :
    19*x = 140*(d-s)^2 ∧ 19*y = s^2 + 120*(d-s)^2 ∧
    19*h = d^2 + 120*(d-s)^2 := by
  have y0 : 19*y - s^2 - 120*(d-s)^2 = 0 := by
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (show (10530:Int) ≠ 0 by decide) ne)
    rw [Int.mul_zero]
    calc
      _ = (-2997*d+4425*s) * small2 t s y s +
          (96147*d-101655*s) * small2 x s y d +
          (135*d-27*s-1026*e) * joined2 (x+t) (d-e+s) (h-e*e+y) (d+s) (h+y) +
          2052 * small3 x s y w d h u - 532 * small3 t s y w s y w -
          342 * joined3 (x+t) (d-e+s) (h-e*e+y) (u-e^3+w) (d+s) (h+y) (u+w) := by
            unfold small2 small3 joined2 joined3
            int_ring
      _ = 0 := by rw [p,q,r,a,b,c]; simp
  have x0 : 19*x - 140*(d-s)^2 = 0 := by
    calc
      _ = small2 x s y d + (19*y - s^2 - 120*(d-s)^2) := by unfold small2; int_ring
      _ = 0 := by rw [p,y0]; rfl
  have h0 : 40 * (19*h - d^2 - 120*(d-s)^2) = 0 := by
    calc
      _ = 37 * small2 x s y d + 37 * small2 t s y s -
          joined2 (x+t) (d-e+s) (h-e*e+y) (d+s) (h+y) +
          34 * (19*y - s^2 - 120*(d-s)^2) := by unfold small2 joined2; int_ring
      _ = 0 := by rw [p,q,r,y0]; rfl
  omega

private theorem separate {xs ys : List Int}
    (n : xs.Nodup) (m : ys.Nodup)
    (p : ∃ i : Int, (∀ x ∈ xs, x%2=i) ∧ (∀ y ∈ ys, y%2=1-i)) :
    (xs ++ ys).Nodup := by
  obtain ⟨i,h,k⟩ := p
  rw [List.Nodup,List.pairwise_append]
  refine ⟨n,m,?_⟩
  intro x hx y hy e
  have := h _ hx
  have := k _ hy
  omega

variable {X T Y R H J K : List Int}

private theorem joined (g : Grid X T Y R H J K) (zero : J.sum = K.sum) (p : J.Perm Y) :
    Cover (X ++ T) (R ++ Y) (H ++ Y) (H ++ Y) := by
  intro x hx y hy
  have l : H ⊆ H ++ Y := fun _ m => List.mem_append.mpr (.inl m)
  have r : J ⊆ H ++ Y := fun _ m => List.mem_append.mpr (.inr (p.subset m))
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · exact ((g.common zero).1 x hx y hy).imp (fun m => r m) (fun m => r m)
  · exact (g.xy x hx y hy).imp (fun m => l m) (fun m => l m)
  · exact (g.tr x hx y hy).imp (fun m => l m) (fun m => l m)
  · exact ((g.common zero).2 x hx y hy).imp (fun m => r m) (fun m => r m)

/-- The three exact moment identities, in the original integral
row coordinates. No diameter classification is needed. -/
theorem Grid.elimination (g : Grid X T Y R H J K) (zero : J.sum = K.sum)
    (vac : 0 ∈ T) (ne : H.sum - Y.sum ≠ 0) :
    19*sq X = 140*(H.sum-Y.sum)^2 ∧
    19*sq Y = Y.sum^2 + 120*(H.sum-Y.sum)^2 ∧
    19*sq H = H.sum^2 + 120*(H.sum-Y.sum)^2 := by
  obtain ⟨p,_,e,q⟩ := g.origin zero vac
  have cov : Cover T Y Y Y := fun t ht y hy =>
    ((g.common zero).2 _ ht _ hy).imp (fun m => p.subset m) (fun m => p.subset m)
  have u := joined g zero p
  have nx := separate g.nx g.nt g.px
  have ny := List.perm_append_comm.nodup (separate g.ny g.nr g.py)
  have lx : (X++T).length=39 := by rw [List.length_append,g.lx,g.lt]
  have ly : (R++Y).length=37 := by rw [List.length_append,g.lr,g.ly]
  have ld : (H++Y).length=38 := by rw [List.length_append,g.lh,g.ly]
  have a := small2_zero g.nx g.ny g.xy (by rw [g.lx]; decide) g.ly g.lh
  have b := small3_zero g.nx g.ny g.xy (by rw [g.lx]; decide) g.ly g.lh
  have c := joined2_zero nx ny u lx ly ld
  have d := joined3_zero nx ny u lx ly ld
  have sr : R.sum = H.sum - e := by
    have h := perm_sum q; rw [List.sum_cons] at h; omega
  have qr : sq R = sq H - e*e := by
    have h : sq H = e*e + sq R := perm_sum (q.map fun z => z*z)
    omega
  have cr : cube R = cube H - e^3 := by
    have h : cube H = e^3 + cube R := perm_sum (q.map fun z => z^3)
    omega
  simp only [Full.join_sq,Full.join_sum,Full.join_cube,g.sx,sr,qr,cr,
    Int.zero_add,Int.add_zero,show (0:Int)^2 = 0 by rfl,
    Int.add_assoc (sq X) (sq T)] at a b c d
  exact eliminate _ _ _ _ _ _ _ _ _ a
    (small2_zero g.nt g.ny cov (by rw [g.lt]; decide) g.ly g.ly) c b
    (small3_zero g.nt g.ny cov (by rw [g.lt]; decide) g.ly g.ly) d ne

end Queen75.Rect39
