import Queen75.ExWeight
import Queen75.ExBounds

/-!
# Four frame inequalities for the blue diagonals in I.8

Use only the real vacant lines, even when reflection would add another
row.  Restrict each direction to its possible closed interval on each
rectangle before applying the two-direction frame inequality.
-/
namespace Queen75.Imbalance
open Queen75.Spacing

private def zone (r c : Int) (zs : List Int) : List Int :=
  zs.filter (fun z => decide (c-r ≤ z ∧ z ≤ c+r))

private theorem zone_small {xs : List Int} (nx : xs.Nodup) (c : Int)
    (par : ∀ x ∈ xs, x%2 = (c-9)%2) :
    (zone 9 c xs).length ≤ 10 := by
  let pool := (List.range 10).map (fun k : Nat => c-9+2*(k:Int))
  have sub : zone 9 c xs ⊆ pool := by
    intro x hx
    simp only [zone,List.mem_filter,decide_eq_true_eq] at hx
    have := par x hx.1
    apply List.mem_map.mpr
    refine ⟨((x-(c-9))/2).toNat,List.mem_range.mpr (by omega),?_⟩
    omega
  have := size_subset (nx.sublist List.filter_sublist) sub
  simpa only [pool,List.length_map,List.length_range] using this

/-- Each half-axis has enough actual lines for the frame inequality.
The two windows need only cover the axis. -/
private theorem zone_sizes {xs : List Int} {A : Int}
    (nx : xs.Nodup) (lx : 19 ≤ xs.length)
    (ax : ∀ x ∈ xs, x%2 = A%2 ∧ A-18 ≤ (x.natAbs:Int) ∧ (x.natAbs:Int) ≤ A) :
    xs.length ≤ (zone 9 (A-9) xs).length + (zone 9 (9-A) xs).length ∧
    9 ≤ (zone 9 (A-9) xs).length ∧ 9 ≤ (zone 9 (9-A) xs).length := by
  have sub : xs ⊆ zone 9 (A-9) xs ++ zone 9 (9-A) xs := by
    intro x hx
    have := ax x hx
    simp only [List.mem_append,zone,List.mem_filter,decide_eq_true_eq,
      hx,true_and]
    omega
  have := size_subset nx sub
  rw [List.length_append] at this
  have := zone_small nx (A-9) (by intro x hx; have := ax x hx; omega)
  have := zone_small nx (9-A) (by intro x hx; have := ax x hx; omega)
  omega

private theorem count_zone (c : Int) (zs : List Int) :
    tot (over c) zs = ((zone 18 c zs).length : Int) := by
  unfold tot zone
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,decide_eq_true_eq]
    unfold over
    split <;> simp [Int.add_comm]

private theorem cap_split (A F : Int) (ls : List Int) :
    cap A F ls = ((zone 18 (A-F) (distinct ls)).length : Int) +
      (zone 18 (F-A) (distinct ls)).length +
      (zone 18 (A+F-18) (distinct ls)).length +
      (zone 18 (18-A-F) (distinct ls)).length := by
  rw [← count_zone,← count_zone,← count_zone,← count_zone]
  unfold cap tot
  induction distinct ls with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold hits4
    omega

private theorem frame_zone {xs ys ds ss : List Int} {p q : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Covered xs ys ds ss)
    (lx : 9 ≤ (zone 9 p xs).length) (ly : 9 ≤ (zone 9 q ys).length) :
    (zone 9 p xs).length + (zone 9 q ys).length ≤
      (zone 18 (q-p) (distinct ds)).length +
      (zone 18 (q+p) (distinct ss)).length + 2 := by
  apply two_directions (xs:=zone 9 p xs) (ys:=zone 9 q ys)
    (nx.sublist List.filter_sublist) (ny.sublist List.filter_sublist)
    (by omega) (by omega)
  intro x hx y hy
  simp only [zone,List.mem_filter,decide_eq_true_eq,mem_distinct] at hx hy ⊢
  rcases cov x hx.1 y hy.1 with h|h
  · exact .inl ⟨h,by omega⟩
  · exact .inr ⟨h,by omega⟩

private theorem four_frames {xs ys ds ss : List Int} {A F : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Covered xs ys ds ss)
    (lx : xs.length = 20) (ly : 19 ≤ ys.length)
    (ax : ∀ x ∈ xs, x%2 = A%2 ∧ A-18 ≤ (x.natAbs:Int) ∧ (x.natAbs:Int) ≤ A)
    (ay : ∀ y ∈ ys, y%2 = F%2 ∧ F-18 ≤ (y.natAbs:Int) ∧ (y.natAbs:Int) ≤ F) :
    70 ≤ cap A F ds + cap A F ss := by
  obtain ⟨cx,xp,xn⟩ := zone_sizes nx (by omega) ax
  obtain ⟨cy,yp,yn⟩ := zone_sizes ny ly ay
  have pp := frame_zone nx ny cov xp yp
  have pn := frame_zone nx ny cov xp yn
  have np := frame_zone nx ny cov xn yp
  have nn := frame_zone nx ny cov xn yn
  rw [show F-9-(A-9) = F-A by omega,show F-9+(A-9) = A+F-18 by omega] at pp
  rw [show 9-F-(A-9) = 18-A-F by omega,show 9-F+(A-9) = A-F by omega] at pn
  rw [show F-9-(9-A) = A+F-18 by omega,show F-9+(9-A) = F-A by omega] at np
  rw [show 9-F-(9-A) = A-F by omega,show 9-F+(9-A) = 18-A-F by omega] at nn
  rw [cap_split,cap_split]
  omega

private theorem blue_real_cover {qs : List Cell} (a b : Int) (dom : Dominates 75 qs) :
    Covered (X qs a) (Dreal qs b) (D (blue qs a b)) (S (blue qs a b)) := by
  have eq : Dreal qs b = (linesOf (qs.map Prod.snd) 0).map (shift (37+b)) := by
    rw [Dreal,D0,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,shift]
    omega
  rw [eq]
  exact translate_grid (subgrid_colour (vacancy_grid dom) 1 0) (37+a) (37+b)

/-- Each of the two directions counts distinct labels. A label in two
overlapping intervals contributes to both, including at the endpoints. -/
theorem Shape.capacity_lower {qs : List Cell} {a b A F : Int}
    (h : Shape qs a b A F 1) (dom : Dominates 75 qs) :
    70 ≤ cap A F (D (blue qs a b)) + cap A F (S (blue qs a b)) := by
  refine four_frames h.common.first.nx h.common.nd (blue_real_cover a b dom)
    h.common.first.xLen ?_ (fun x hx => (h.x_iff x).mp hx) ?_
  · rw [Dreal,List.length_map]
    exact h.common.first.dLen.1
  · intro y hy
    exact (h.d_iff y).mp (mem_mirror.mpr (.inl hy))

end Queen75.Imbalance
