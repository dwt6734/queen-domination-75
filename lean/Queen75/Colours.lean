import Queen75.Frame

/-! I.2 and I.5. The shift by (37,37) reverses both axis parities
and preserves the square colour. -/
namespace Queen75

private theorem double_len (qs : List Cell) (f g : Cell → Nat) :
    (qs.flatMap fun q => [f q, g q]).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem grid_bound_pos {xs ys : List Nat} {qs : List Cell}
    (cx : xs.Nodup) (ry : ys.Nodup) (lx : 0 < xs.length) (ly : 0 < ys.length)
    (cov : GridCovered xs ys qs) :
    xs.length + ys.length ≤ 2 * qs.length + 2 := by
  by_cases hx : 2 ≤ xs.length
  · by_cases hy : 2 ≤ ys.length
    · exact grid_bound cx ry hx hy cov
    · obtain ⟨y,hy'⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ly)
      have h : xs ⊆ qs.flatMap (fun q => [q.1+y-q.2, q.1+q.2-y]) := by
        intro x hmem
        obtain ⟨q,hq,d⟩ := cov x hmem y hy'
        refine List.mem_flatMap.mpr ⟨q,hq,?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hb := size_subset cx h
      rw [double_len qs (fun q => q.1+y-q.2) (fun q => q.1+q.2-y)] at hb
      omega
  · obtain ⟨x,hx'⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp lx)
    have h : ys ⊆ qs.flatMap (fun q => [x+q.2-q.1, q.1+q.2-x]) := by
      intro y hmem
      obtain ⟨q,hq,d⟩ := cov x hx' y hmem
      refine List.mem_flatMap.mpr ⟨q,hq,?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hb := size_subset ry h
    rw [double_len qs (fun q => x+q.2-q.1) (fun q => q.1+q.2-x)] at hb
    omega

def byParity {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :=
  xs.filter fun x => f x % 2 == i

theorem parity_lengths {α : Type} (f : α → Nat) (xs : List α) :
    (byParity f xs 0).length + (byParity f xs 1).length = xs.length := by
  have h : (fun x => !(f x % 2 == 0)) = (fun x => f x % 2 == 1) := by
    funext x
    have hi : f x % 2 = 0 ∨ f x % 2 = 1 := by omega
    rcases hi with hi|hi <;> simp [hi]
  have t := length_partition xs (fun x => f x % 2 == 0)
  rw [h] at t
  exact t

def squareSum (q : Cell) := q.1 + q.2

theorem subgrid_colour {xs ys : List Nat} {qs : List Cell}
    (cov : GridCovered xs ys qs) (i j : Nat) :
    GridCovered (byParity id xs i) (byParity id ys j)
      (byParity squareSum qs ((i+j)%2)) := by
  intro x hx y hy
  simp only [byParity, List.mem_filter, id_eq, beq_iff_eq] at hx hy
  obtain ⟨q,hq,h⟩ := cov x hx.1 y hy.1
  refine ⟨q, List.mem_filter.mpr ⟨hq,?_⟩, h⟩
  have hh := same_colour x y q.1 q.2 h
  simp only [squareSum,beq_iff_eq]
  omega

/-- Necessary alternatives. The first is the orthodox case. -/
theorem colour_alternatives {qs : List Cell} (dom : Dominates 75 qs) (hk : qs.length = 38) :
    let x := fun i => (byParity id (vacant 75 (qs.map Prod.fst)) i).length
    let y := fun j => (byParity id (vacant 75 (qs.map Prod.snd)) j).length
    let g := fun c => (byParity squareSum qs c).length
    ((x 0 = 0 ∨ x 1 = 0) ∧ (y 0 = 0 ∨ y 1 = 0)) ∨
    (18 ≤ g 0 ∧ 18 ≤ g 1 ∧ g 0 ≤ 20 ∧ g 1 ≤ 20 ∧
     16 ≤ x 0 ∧ x 0 ≤ 21 ∧ 16 ≤ x 1 ∧ x 1 ≤ 21 ∧
     16 ≤ y 0 ∧ y 0 ≤ 21 ∧ 16 ≤ y 1 ∧ y 1 ≤ 21) := by
  let xs := vacant 75 (qs.map Prod.fst)
  let ys := vacant 75 (qs.map Prod.snd)
  have xp := parity_lengths id xs
  have yp := parity_lengths id ys
  have gp := parity_lengths squareSum qs
  obtain ⟨sx,sy,_⟩ := vacancies_38 dom hk
  change 37 ≤ xs.length at sx
  change 37 ≤ ys.length at sy
  have xn : xs.Nodup := List.nodup_range.sublist List.filter_sublist
  have yn : ys.Nodup := List.nodup_range.sublist List.filter_sublist
  have b : ∀ i j, 0 < (byParity id xs i).length → 0 < (byParity id ys j).length →
      (byParity id xs i).length + (byParity id ys j).length ≤
        2 * (byParity squareSum qs ((i+j)%2)).length + 2 :=
    fun i j u v => grid_bound_pos (xn.sublist List.filter_sublist)
      (yn.sublist List.filter_sublist) u v (subgrid_colour (vacancy_grid dom) i j)
  have b00 := b 0 0
  have b01 := b 0 1
  have b10 := b 1 0
  have b11 := b 1 1
  simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at b00 b01 b10 b11
  dsimp only
  unfold xs ys at *
  omega
end Queen75
