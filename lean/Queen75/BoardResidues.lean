import Queen75.Colours
import Queen75.Local

/-!
A direct application of the concentration obstruction to a board.
All four diagonal covers are derived from domination. The two
translation offsets are arbitrary and independent.
-/
namespace Queen75.Spacing

def shift (c : Int) (i : Nat) : Int := (i : Int) - c
def move (a b : Int) (q : Cell) : Pt := (shift a q.1, shift b q.2)
def linesOf (ts : List Nat) (i : Nat) := byParity id (vacant 75 ts) i
def colour (qs : List Cell) (k : Nat) := byParity squareSum qs k
def score (qs : List Cell) (k : Nat) (a b : Int) :=
  let group := (colour qs k).map (move a b)
  nr 0 (D group) + nr 0 (S group)

private theorem shifted_axis {ts : List Nat} {i : Nat} (a : Int)
    (h : 17 ≤ (linesOf ts i).length) : ParityAxis ((linesOf ts i).map (shift a)) := by
  have h0 : (linesOf ts i).Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨?_,by simpa using h,⟨-a,?_⟩,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    exact h0.imp (by intro x y hxy; unfold shift; omega)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hu' := (vacant_mem.mp (List.mem_filter.mp hu).1).1
    unfold shift
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    simp only [linesOf,byParity,List.mem_filter,beq_iff_eq,id_eq] at hu hv
    unfold shift
    omega

private theorem shifted_cover {qs : List Cell} (dom : Dominates 75 qs) (a b : Int)
    (i j : Nat) :
    let group := (colour qs ((i+j)%2)).map (move a b)
    Covered ((linesOf (qs.map Prod.fst) i).map (shift a))
      ((linesOf (qs.map Prod.snd) j).map (shift b)) (D group) (S group) := by
  intro group x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨q,hq,hit⟩ := subgrid_colour (vacancy_grid dom) i j u hu v hv
  have m : move a b q ∈ group := List.mem_map.mpr ⟨q,hq,rfl⟩
  rcases hit with d|s
  · left
    exact List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩
  · right
    exact List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩

private theorem colour_perm (qs : List Cell) :
    (colour qs 0 ++ colour qs 1).Perm qs := by
  have h : (fun q => !(squareSum q % 2 == 0)) = (fun q => squareSum q % 2 == 1) := by
    funext q
    have hi : squareSum q % 2 = 0 ∨ squareSum q % 2 = 1 := by omega
    rcases hi with hi|hi <;> simp [hi]
  have p := List.filter_append_perm (fun q => squareSum q % 2 == 0) qs
  rw [h] at p
  exact p

private theorem shifted_rows {qs : List Cell} (a b : Int) (ok : Legal 75 qs)
    (dist : (qs.map Prod.snd).Nodup) {r s : List Cell} (p : (r ++ s).Perm qs) :
    let ys := rows (r.map (move a b) ++ s.map (move a b))
    ys.Nodup ∧ ∃ c : Int, ∀ y ∈ ys, c ≤ y ∧ y ≤ c+74 := by
  let f : Cell → Int := fun q => shift b q.2
  have perm : (rows (r.map (move a b) ++ s.map (move a b))).Perm (qs.map f) := by
    unfold rows
    rw [← List.map_append,List.map_map]
    exact p.map f
  constructor
  · apply perm.nodup_iff.mpr
    rw [List.Nodup,List.pairwise_map] at dist ⊢
    exact dist.imp (by intro x y hxy; unfold f shift; omega)
  · refine ⟨-b,?_⟩
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
    have hq' := (ok.2 q hq).2
    unfold f shift
    omega

/-- On either colour at most 33 of the 38 diagonal labels are
multiples of three, counting both directions with multiplicity.
This holds in every integral translate under the profile assumptions. -/
theorem board_mod_three {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (dist : (qs.map Prod.snd).Nodup)
    (c0 : (colour qs 0).length = 19) (c1 : (colour qs 1).length = 19)
    (cx : ∀ i, i ≤ 1 → 17 ≤ (linesOf (qs.map Prod.fst) i).length)
    (cy : ∀ i, i ≤ 1 → 17 ≤ (linesOf (qs.map Prod.snd) i).length)
    (a b : Int) : score qs 0 a b ≤ 33 ∧ score qs 1 a b ≤ 33 := by
  have p := colour_perm qs
  have len := p.length_eq
  rw [List.length_append,c0,c1] at len
  obtain ⟨ex,ey,_⟩ := vacancies_38 dom len.symm
  let xs := linesOf (qs.map Prod.fst) 0
  let ts := linesOf (qs.map Prod.fst) 1
  let ys := linesOf (qs.map Prod.snd) 0
  let rs := linesOf (qs.map Prod.snd) 1
  have xx : 37 ≤ (xs.map (shift a)).length + (ts.map (shift a)).length := by
    rw [List.length_map,List.length_map]
    exact (parity_lengths id (vacant 75 (qs.map Prod.fst))).symm ▸ ex
  have yy : 37 ≤ (ys.map (shift b)).length + (rs.map (shift b)).length := by
    rw [List.length_map,List.length_map]
    exact (parity_lengths id (vacant 75 (qs.map Prod.snd))).symm ▸ ey
  have x0 := shifted_axis a (cx 0 (by decide))
  have x1 := shifted_axis a (cx 1 (by decide))
  have y0 := shifted_axis b (cy 0 (by decide))
  have y1 := shifted_axis b (cy 1 (by decide))
  have lr : ((colour qs 0).map (move a b)).length = 19 := by simp [c0]
  have lb : ((colour qs 1).map (move a b)).length = 19 := by simp [c1]
  have c := shifted_cover dom a b
  constructor
  · have h := shifted_rows a b ok dist p
    exact Nat.le_of_not_lt (no_residue_concentration x0 y0 x1 y1 xx yy lr lb h.1 h.2
      (c 0 0) (c 1 1) (c 0 1) (c 1 0))
  · have h := shifted_rows a b ok dist (List.perm_append_comm.trans p)
    rw [Nat.add_comm] at yy
    exact Nat.le_of_not_lt (no_residue_concentration x0 y1 x1 y0 xx yy lb lr h.1 h.2
      (c 0 1) (c 1 0) (c 0 0) (c 1 1))
end Queen75.Spacing
