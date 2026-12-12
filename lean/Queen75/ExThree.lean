import Queen75.ExDefs

/-!
I.7. The obstruction modulo three for the 18+20 split.
In fact we need only the first axis and a common residue for all
18 labels. All grid counts use real vacant lines.
-/
namespace Queen75.Imbalance
open Queen75.Spacing

private theorem ex_axis {ts : List Nat} {i : Nat} (a : Int)
    (many : 17 ≤ (linesOf ts i).length) :
    ParityAxis ((linesOf ts i).map (shift a)) := by
  refine ⟨shifted_nd _ _ _, by simpa, ⟨-a,?_⟩,?_⟩
  · intro x hx
    have := shifted_range hx
    omega
  · intro x hx y hy
    have := shifted_range hx
    have := shifted_range hy
    omega

private theorem ex_cap {xs : List Int} (h : ParityAxis xs) (i : Int) :
    nr i xs ≤ 13 := by
  obtain ⟨c,hc⟩ := h.bounds
  let f : Int → Nat := fun x => ((x-c)/6).toNat
  have nd : ((res i xs).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (show (res i xs).Nodup from
      h.distinct.sublist List.filter_sublist)
    intro x y hx hy ne
    simp only [res,List.mem_filter,beq_iff_eq] at hx hy
    have := hc _ hx.1
    have := hc _ hy.1
    have := h.parity _ hx.1 _ hy.1
    unfold f
    omega
  have sub : (res i xs).map f ⊆ List.range 13 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have := hc z (List.mem_filter.mp hz).1
    apply List.mem_range.mpr
    unfold f
    omega
  have := size_subset nd sub
  rw [List.length_map,List.length_range] at this
  exact this

private theorem ex_partition (xs : List Int) :
    nr 0 xs + nr 1 xs + nr 2 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold nr res at *
    have tri : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    rcases tri with e|e|e <;> simp [List.filter_cons,e] <;> omega

private theorem ex_both {xs : List Int} (ax : ParityAxis xs)
    (nz : ∀ x ∈ xs, x%3 ≠ 0) :
    nr 1 xs + nr 2 xs = xs.length ∧ 2 ≤ (res 1 xs).length ∧
    2 ≤ (res 2 xs).length := by
  have hl : res 0 xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp only [res,List.mem_filter,beq_iff_eq] at hx
    exact nz x hx.1 hx.2
  have h0 : nr 0 xs = 0 := by simp [nr,hl]
  have := ax.many
  have := ex_cap ax 1
  have := ex_cap ax 2
  have := ex_partition xs
  change _ ∧ 2 ≤ nr 1 xs ∧ 2 ≤ nr 2 xs
  omega

/-- Split the cross product of actual X and D rows into four rectangles.
Each zero label is counted twice and each nonzero label once. -/
private theorem ex_lower {xs ys ds ss : List Int}
    (ax : ParityAxis xs) (ay : ParityAxis ys)
    (nxs : ∀ x ∈ xs, x%3 ≠ 0) (nys : ∀ y ∈ ys, y%3 ≠ 0)
    (lx : xs.length = 20) (ly : 19 ≤ ys.length)
    (ld : ds.length = 20) (ls : ss.length = 20)
    (cov : Covered xs ys ds ss) : 30 ≤ nr 0 ds + nr 0 ss := by
  have pair (i j : Int) (hi : 2 ≤ (res i xs).length) (hj : 2 ≤ (res j ys).length) :
      nr i xs + nr j ys ≤ nr ((j-i)%3) ds + nr ((j+i)%3) ss + 2 := by
    apply two_directions (ax.distinct.sublist List.filter_sublist)
      (ay.distinct.sublist List.filter_sublist) hi hj
    intro x hx y hy
    simp only [res,List.mem_filter,beq_iff_eq] at hx hy ⊢
    rcases cov _ hx.1 _ hy.1 with h|h
    · exact .inl ⟨h,by omega⟩
    · exact .inr ⟨h,by omega⟩
  obtain ⟨cx,u,v⟩ := ex_both ax nxs
  obtain ⟨cy,p,q⟩ := ex_both ay nys
  have h₁ : nr 1 xs + nr 1 ys ≤ nr 0 ds + nr 2 ss + 2 := pair 1 1 u p
  have h₂ : nr 1 xs + nr 2 ys ≤ nr 1 ds + nr 0 ss + 2 := pair 1 2 u q
  have h₃ : nr 2 xs + nr 1 ys ≤ nr 2 ds + nr 0 ss + 2 := pair 2 1 v p
  have h₄ : nr 2 xs + nr 2 ys ≤ nr 0 ds + nr 1 ss + 2 := pair 2 2 v q
  have := ex_partition ds
  have := ex_partition ss
  omega

/-- Columns of queens that cannot supply two labels divisible by three. -/
private def singleCols (qs : List Pt) :=
  (qs.map Prod.fst).filter (fun z => decide (z%3 ≠ 0))

private theorem ex_upper (qs : List Pt) :
    (singleCols qs).length + nr 0 (D qs) + nr 0 (S qs) ≤ 2*qs.length := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons p qs ih =>
    unfold singleCols nr res D S at *
    simp only [List.filter_cons,List.map_cons,List.length_cons,beq_iff_eq,
      decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem ex_singles {qs : List Cell} {a : Int} (h : FirstAxis qs a)
    (b : Int) (cols : ∀ p ∈ red qs a b, p.1%3 = 0) :
    12 ≤ (singleCols (blue qs a b)).length := by
  let u := 37+a
  let board := (List.range 75).map (shift u)
  let mult := (List.range 25).map (fun j : Nat => 3*(j:Int)-u+u%3)
  let vac := vacant 75 (qs.map Prod.fst)
  have vl : vac.length ≤ 38 := by
    have len := parity_lengths id vac
    have c := h.cOrig.2
    rw [C0,List.length_map] at c
    change (byParity id vac 0).length ≤ 18 at c
    have x : (byParity id vac 1).length = 20 := h.orient
    omega
  have nd : board.Nodup := by
    unfold board
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=75)).imp (by intro x y ne; unfold shift; omega)
  have sub : board ⊆ mult ++ vac.map (shift u) ++ singleCols (blue qs a b) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have bound := List.mem_range.mp hi
    rw [List.mem_append,List.mem_append]
    by_cases z : shift u i % 3 = 0
    · left; left
      apply List.mem_map.mpr
      refine ⟨i/3,List.mem_range.mpr (by omega),?_⟩
      unfold shift at *
      omega
    by_cases used : i ∈ qs.map Prod.fst
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
      let w := move u (37+b) p
      have k : squareSum p % 2 = 1 := by
        by_cases hz : squareSum p % 2 = 0
        · have hm : w ∈ red qs a b :=
            List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr hz⟩,rfl⟩
          exact (z (cols w hm)).elim
        omega
      have hw : w ∈ blue qs a b :=
        List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr k⟩,rfl⟩
      exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,hw,rfl⟩,by simp [z]⟩)
    · exact .inl (.inr (List.mem_map.mpr ⟨i,vacant_mem.mpr ⟨bound,used⟩,rfl⟩))
  have := size_subset nd sub
  simp only [board,mult,List.length_map,List.length_range,List.length_append] at this
  omega

/-- The 18 label values cannot all be congruent to the same integer
modulo three, without any hypothesis of symmetry of their row coordinates. -/
theorem FirstAxis.not_congruent_three {qs : List Cell} {a : Int}
    (h : FirstAxis qs a) (dom : Dominates 75 qs) (b : Int)
    (mod3 : ∀ z ∈ L qs a, (z-b)%3 = 0) : False := by
  let u := 37+a
  let v := 37+b
  have redD : ∀ z ∈ D (red qs a b), z%3 = 0 := by
    intro z hz
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    have m : move u 37 q ∈ group qs a := List.mem_map.mpr ⟨q,hq,rfl⟩
    have t := mod3 _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    simp only [move,shift,u] at t ⊢
    omega
  have redS : ∀ z ∈ S (red qs a b), z%3 = 0 := by
    intro z hz
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    have m : move u 37 q ∈ group qs a := List.mem_map.mpr ⟨q,hq,rfl⟩
    have t := mod3 _ ((h.same _).mpr (List.mem_map.mpr ⟨_,m,rfl⟩))
    simp only [move,shift,u] at t ⊢
    omega
  have col : ∀ p ∈ red qs a b, p.1%3 = 0 := by
    intro p hp
    have := redD _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have := redS _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    omega
  let xs := fun i => (linesOf (qs.map Prod.fst) i).map (shift u)
  let ys := fun j => (linesOf (qs.map Prod.snd) j).map (shift v)
  have lx : (linesOf (qs.map Prod.fst) 1).length = 20 := h.orient
  have lc := h.cOrig.1
  have ly := h.yLen
  have ld := h.dLen.1
  rw [C0,List.length_map] at lc
  rw [Y0,List.length_map] at ly
  rw [D0,List.length_map] at ld
  have ax : ParityAxis (xs 1) := ex_axis u (by omega)
  have ac : ParityAxis (xs 0) := ex_axis u lc
  have ay : ParityAxis (ys 1) := ex_axis v (by omega)
  have ad : ParityAxis (ys 0) := ex_axis v (by omega)
  have avoid (i : Nat) (hi : ParityAxis (xs i)) (hj : ParityAxis (ys i)) :
      (∀ x ∈ xs i, x%3 ≠ 0) ∧ (∀ y ∈ ys i, y%3 ≠ 0) := by
    apply no_vacant_multiples_of_three (ds:=[]) (ss:=[]) hi hj _ (by decide)
    have grid := subgrid_colour (vacancy_grid dom) i i
    rw [show (i+i)%2 = 0 from by omega] at grid
    have cov : Covered (xs i) (ys i) (D (red qs a b)) (S (red qs a b)) :=
      translate_grid grid u v
    intro x hx y hy
    rcases cov x hx y hy with dh|sh
    · exact .inl (redD _ dh)
    · exact .inr (.inl (redS _ sh))
  have cov : Covered (xs 1) (ys 0) (D (blue qs a b)) (S (blue qs a b)) :=
    translate_grid (subgrid_colour (vacancy_grid dom) 1 0) u v
  have bl : (blue qs a b).length = 20 := by
    rw [blue,List.length_map]
    exact h.profile.2.1
  have high := ex_lower ax ad (avoid 1 ax ay).1 (avoid 0 ac ad).2
    (by simpa [xs] using lx) (by simpa [ys] using ld)
    (by simpa [D] using bl) (by simpa [S] using bl) cov
  have := ex_upper (blue qs a b)
  have := ex_singles h b col
  omega

/-- The odd spacing in the exceptional profile must be one. -/
theorem Shape.spacing_one {qs : List Cell} {a b A F g : Int}
    (h : Shape qs a b A F g) (dom : Dominates 75 qs) : g = 1 := by
  rcases h.gap with h₁|h₃
  · exact h₁
  exfalso
  apply h.common.first.not_congruent_three dom b
  intro z hz
  have k : z-b ∈ K qs a b := List.mem_map.mpr ⟨z,hz,rfl⟩
  have d := h.left.label_dvd k
  rw [show A-(A-g) = 3 from by omega] at d
  omega

end Queen75.Imbalance
