import Queen75.Problem

/- A separate corollary for placements with no coinciding queens.
   Each occupied square has exactly one index. -/
namespace DistinctBoard
open Queen75

private def cells : List Cell :=
  (List.range 5625).map fun i => (i / 75, i % 75)

private theorem size : cells.length = 5625 := by
  rw [cells, List.length_map, List.length_range]

private theorem nd : cells.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [cells, List.getElem_map, List.getElem_range, ne_eq, Prod.mk.injEq]
  omega

private theorem mem (q : Cell) : q ∈ cells ↔ OnBoard 75 q := by
  rcases q with ⟨x,y⟩
  simp only [cells, List.mem_map, List.mem_range, Prod.mk.injEq, OnBoard]
  constructor
  · rintro ⟨i, hi, e⟩
    omega
  · intro h
    exact ⟨75*x+y, by omega⟩

private theorem step {k : Nat} (c : HasCover 75 k) (small : k < 5625) :
    HasCover 75 (k+1) := by
  obtain ⟨qs, ⟨uq,hq⟩, len, dom⟩ := c
  have fresh : ∃ q ∈ cells, q ∉ qs := by
    apply Classical.byContradiction
    intro h
    have sub : cells ⊆ qs := by
      intro p hp
      exact Classical.byContradiction fun hn => h ⟨p,hp,hn⟩
    have b := size_subset nd sub
    rw [size, len] at b
    omega
  obtain ⟨q,h,f⟩ := fresh
  refine ⟨q :: qs, ⟨List.nodup_cons.mpr ⟨f,uq⟩,?_⟩, by simp [len], ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact (mem _).mp h
    · exact hq _ hm
  · intro p hp
    obtain ⟨u,hu,hit⟩ := dom p hp
    exact ⟨u,List.mem_cons_of_mem _ hu,hit⟩

theorem list_sizes (k : Nat) : HasCover 75 k ↔ 39 ≤ k ∧ k ≤ 5625 := by
  constructor
  · intro h
    refine ⟨lower39 h,?_⟩
    obtain ⟨l,hl,len,_⟩ := h
    have bound := size_subset hl.1 (show l ⊆ cells from fun p hp => (mem p).mpr (hl.2 p hp))
    rwa [size,len] at bound
  · rintro ⟨lo,hi⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 38
      · subst k; exact upper39
      · exact step (ih (by omega) (by omega)) (by omega)

private theorem get_injective {qs : List Cell} (ok : Legal 75 qs)
    (i j : Fin qs.length) (eq : Standard.indexed ok i = Standard.indexed ok j) : i = j := by
  have same : qs[i.val] = qs[j.val] := congrArg Standard.toCell eq
  have lt := List.pairwise_iff_getElem.mp ok.1
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (lt _ _ i.isLt j.isLt h same)
  · exact Fin.ext h
  · exact False.elim (lt _ _ j.isLt i.isLt h same.symm)

theorem distinct_queens (k : Nat) :
    (∃ f : Fin k → Fin 75 × Fin 75,
      (∀ i j, f i = f j → i = j) ∧
      ∀ a b : Fin 75, ∃ i : Fin k,
        (f i).1 = a ∨ (f i).2 = b ∨
        ((f i).1.val - (a.val : Int)).natAbs = ((f i).2.val - (b.val : Int)).natAbs) ↔
      39 ≤ k ∧ k ≤ 5625 := by
  have diag (x y : Fin 75) :
      (x.val - (y.val : Int)).natAbs = Standard.absDiff x.val y.val := by
    unfold Standard.absDiff
    omega
  rw [← list_sizes]
  constructor
  · rintro ⟨f,hin,dom⟩
    let l := List.ofFn fun i => Standard.toCell (f i)
    refine ⟨l,⟨?_,?_⟩,List.length_ofFn,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      simp only [l,List.getElem_ofFn]
      intro he
      have aux (u v : Fin k) (eq : Standard.toCell (f u) = Standard.toCell (f v)) : u = v :=
        hin _ _ (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
      have := aux _ _ he
      exact (Nat.ne_of_lt lt) (congrArg Fin.val this)
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨(f i).1.isLt,(f i).2.isLt⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      let p : Standard.Square := (⟨x,hx⟩,⟨y,hy⟩)
      obtain ⟨i,h⟩ := dom p.1 p.2
      rw [diag,diag] at h
      exact ⟨Standard.toCell (f i),List.mem_ofFn.mpr ⟨i,rfl⟩,
        (Standard.attacks_iff _ p).mp h⟩
  · rintro ⟨qs,ok,rfl,dom⟩
    refine ⟨Standard.indexed ok,get_injective ok,?_⟩
    intro a b
    obtain ⟨i,h⟩ := Standard.indexed_dominates ok dom (a,b)
    exact ⟨i,by rw [diag,diag]; exact h⟩

end DistinctBoard

#check DistinctBoard.distinct_queens
#print axioms DistinctBoard.distinct_queens
