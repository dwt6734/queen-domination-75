import Queen75.ExDefs

/-!
# Common symmetry and the two possible spacings in I.7

First apply the symmetric rectangle theorem to the 20 by 18 grid.
Its last positive label bounds the spacing. To exclude a fixed point
on the second row axis, count the 38 even board columns (odd before
the second translation) in the union of the 18 reflected columns
and the 11 columns from the other colour.
-/
namespace Queen75.Imbalance
open Queen75.Spacing Queen75.ZI

variable {qs : List Cell} {a b A B F g : Int}

theorem Common.kLen (h : Common qs a b) : (K qs a b).length = 18 := by
  rw [K,List.length_map,h.first.lLen]

theorem Common.yLen (h : Common qs a b) : (Y qs b).length = 18 := by
  rw [Y,List.length_map,h.first.yLen]

private theorem subtract_nd {xs : List Int} (h : xs.Nodup) (b : Int) :
    (xs.map (·-b)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp (by intro x y hxy; change x-b ≠ y-b; omega)

theorem Common.ny (h : Common qs a b) : (Y qs b).Nodup := subtract_nd h.first.ny b

theorem Common.nd (h : Common qs a b) : (Dreal qs b).Nodup := subtract_nd h.first.nd b

theorem Common.k_odd (h : Common qs a b) {z : Int} (hz : z ∈ K qs a b) : z%2 = 1 := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have := h.first.pl _ ht
  have := h.opposite
  omega

theorem Common.red_labels (h : Common qs a b) {q : Pt} (hq : q ∈ red qs a b) :
    q.2-q.1 ∈ K qs a b ∧ q.2+q.1 ∈ K qs a b := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have hm : move (37+a) 37 p ∈ group qs a := List.mem_map.mpr ⟨p,hp,rfl⟩
  have hd : (move (37+a) 37 p).2 - (move (37+a) 37 p).1 ∈ L qs a :=
    List.mem_map.mpr ⟨_,hm,rfl⟩
  have hs : (move (37+a) 37 p).2 + (move (37+a) 37 p).1 ∈ L qs a :=
    (h.first.same _).mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)
  exact ⟨List.mem_map.mpr ⟨_,hd,by simp only [move,shift]; omega⟩,
    List.mem_map.mpr ⟨_,hs,by simp only [move,shift]; omega⟩⟩

private theorem shift_cover {xs ys ls : List Int} (b : Int) (h : Cover xs ys ls ls) :
    Cover xs (ys.map (·-b)) (ls.map (·-b)) (ls.map (·-b)) := by
  intro x hx y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  rcases h x hx t ht with hd|hs
  · exact Or.inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,hs,by omega⟩)

private theorem transposed (h : Common qs a b) :
    Cover (Dwide qs b) (C qs a) (K qs a b) (K qs a b) := by
  apply mirror_cover
  intro x hx y hy
  rcases shift_cover b h.first.cd y hy x hx with hd|hs
  · exact Or.inl (by rw [← Int.neg_sub]; exact h.sk _ hd)
  · exact Or.inr (by rw [Int.add_comm]; exact hs)

/-- The last positive label is below A+B and A is at most 36. -/
private theorem spacing (h : Common qs a b)
    (w : WideSymm (X qs a) (Y qs b) (K qs a b) A B) : A-B = 1 ∨ A-B = 3 := by
  have pos := w.gap
  have odd := h.k_odd w.delta
  have last := w.last_label.1
  rw [h.kLen] at last
  change 17*(A-B) ∈ K qs a b at last
  have small := w.limits _ last (by omega)
  have upper := h.first.xBound _ w.maxX
  omega

private theorem label_test (h : Common qs a b)
    (w : WideSymm (X qs a) (Y qs b) (K qs a b) A B) (z : Int) :
    z ∈ K qs a b ↔ z%2 = 1 ∧ A-B ∣ z ∧ -17*(A-B) ≤ z ∧ z ≤ 17*(A-B) := by
  rw [w.label_iff,h.kLen]
  rcases spacing h w with hg|hg <;> rw [hg]
  · constructor
    · rintro ⟨j,hj,e⟩; omega
    · intro hz
      by_cases pos : 0 ≤ z
      · exact ⟨((z-1)/2).toNat,by omega,by omega⟩
      · exact ⟨((-z-1)/2).toNat,by omega,by omega⟩
  · constructor
    · rintro ⟨j,hj,e⟩; omega
    · intro hz
      by_cases pos : 0 ≤ z
      · exact ⟨((z-3)/6).toNat,by omega,by omega⟩
      · exact ⟨((-z-3)/6).toNat,by omega,by omega⟩

private theorem constraints (h : Common qs a b)
    (w : WideSymm (X qs a) (Y qs b) (K qs a b) A B) {q : Pt} (hq : q ∈ red qs a b) :
    A-B ∣ q.1 ∧ A-B ∣ q.2 ∧ q.1.natAbs + q.2.natAbs ≤ 17*(A-B) := by
  obtain ⟨hd,hs⟩ := h.red_labels hq
  rw [label_test h w] at hd hs
  rcases spacing h w with hg|hg <;> rw [hg] at hd hs ⊢ <;> omega

theorem Shape.red_constraints (h : Shape qs a b A F g) {q : Pt} (hq : q ∈ red qs a b) :
    g ∣ q.1 ∧ g ∣ q.2 ∧ q.1.natAbs + q.2.natAbs ≤ 17*g := by
  have m := constraints h.common h.left hq
  rw [show A-(A-g)=g by omega] at m
  exact m

private theorem column_count (h : Common qs a b)
    (incl : ∀ q ∈ cellGroup qs 0 0, shift (37+a) q.1 ∈ C qs a) : False := by
  let board := byParity id (List.range 75) 0
  let other := cellGroup qs 0 1
  have n : (board.map (shift (37+a))).Nodup := by
    have nd : board.Nodup := List.nodup_range.sublist List.filter_sublist
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intro x y hxy; unfold shift; omega)
  have sub : board.map (shift (37+a)) ⊆ C qs a ++ other.map (fun q => shift (37+a) q.1) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr,hp⟩ := List.mem_filter.mp ht
    change (t%2 == 0) = true at hp
    by_cases occ : t ∈ qs.map Prod.fst
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp occ
      by_cases par : q.2%2 = 0
      · have hm : q ∈ cellGroup qs 0 0 := List.mem_filter.mpr ⟨hq,by simp [hp,par]⟩
        exact List.mem_append.mpr (.inl (incl q hm))
      · have he : q.2%2 = 1 := by omega
        have hm : q ∈ other := List.mem_filter.mpr ⟨hq,by simp [hp,he]⟩
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,hm,rfl⟩))
    · have hv : t ∈ linesOf (qs.map Prod.fst) 0 :=
        List.mem_filter.mpr ⟨vacant_mem.mpr ⟨List.mem_range.mp hr,occ⟩,hp⟩
      exact List.mem_append.mpr (.inl (mem_mirror.mpr (.inl (List.mem_map.mpr ⟨_,hv,rfl⟩))))
  have hb : board.length = 38 := by decide +kernel
  have z := size_subset n sub
  rw [List.length_map,hb,List.length_append,h.first.cLen,List.length_map] at z
  have p := h.first.profile
  unfold Exceptional18 at p
  unfold other at z
  omega

/-- If zero is a reflected row, every element of C is a label and
conversely. All ten queens of the matching parity class would then
use translated columns in C. -/
private theorem no_centre (h : Common qs a b)
    (w : WideSymm (X qs a) (Y qs b) (K qs a b) A B) : 0 ∉ Dwide qs b := by
  intro z
  have sub : C qs a ⊆ K qs a b := by
    intro t ht
    simpa using transposed h 0 z t ht
  have back : K qs a b ⊆ C qs a := by
    obtain ⟨r,p⟩ := Even.extraction _ _ h.first.nc sub
    have e := p.length_eq
    rw [List.length_append,h.kLen,h.first.cLen] at e
    rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at p
    exact p.subset
  have ae : a%2 = 0 := by
    have := h.first.pc _ (back w.delta)
    have := h.k_odd w.delta
    omega
  apply column_count h
  intro q hq
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true,beq_iff_eq] at hp
  have hc : q ∈ colour qs 0 := List.mem_filter.mpr ⟨hm,by simp only [squareSum,beq_iff_eq]; omega⟩
  have hr : move (37+a) (37+b) q ∈ red qs a b := List.mem_map.mpr ⟨q,hc,rfl⟩
  apply back
  rw [label_test h w]
  have c := constraints h w hr
  simp only [move,shift] at c ⊢
  exact ⟨by omega,c.1,by omega,by omega⟩

/-- The reflected row list is even and contains at least 19 distinct
original rows. The two-direction perimeter bound makes 20 sharp. -/
private theorem reflected_size (h : Common qs a b)
    (w : WideSymm (X qs a) (Y qs b) (K qs a b) A B) : (Dwide qs b).length = 20 := by
  have nd : (Dwide qs b).Nodup := nd_distinct _
  have ev := symmetric_even nd (mirror_symm _) (no_centre h w)
  have sub : Dreal qs b ⊆ Dwide qs b := fun _ hx => mem_mirror.mpr (.inl hx)
  have lo := size_subset h.nd sub
  rw [Dreal,List.length_map] at lo
  have := h.first.dLen
  have := h.first.cLen
  have := h.kLen
  have hi := two_directions nd h.first.nc (by omega) (by omega) (transposed h)
  omega

/-- The least positive label gives a common spacing for both rectangles. -/
theorem Common.shape (h : Common qs a b) : ∃ A F g : Int, Shape qs a b A F g := by
  have := h.kLen
  have := h.yLen
  have := h.first.xLen
  have := h.first.cLen
  have cov : Cover (X qs a) (Y qs b) (K qs a b) (K qs a b) := shift_cover b h.first.xy
  obtain ⟨A,B,left⟩ := symmetric_wide h.first.nx h.ny cov
    (by omega) (by omega) (by omega) (by omega) h.first.xSym h.sy h.sk
  have dl := reflected_size h left
  have nd : (Dwide qs b).Nodup := nd_distinct _
  obtain ⟨F,G,right⟩ := symmetric_wide nd h.first.nc (transposed h)
    (by omega) (by omega) (by omega) (by omega) (mirror_symm _) h.first.cSym h.sk
  have := left.gap
  have := right.gap
  have := left.limits _ right.delta (by omega)
  have := right.limits _ left.delta (by omega)
  refine ⟨A,F,A-B,h,?_,?_,spacing h left,dl⟩
  · rw [show A-(A-B)=B by omega]; exact left
  · rw [show F-(A-B)=G by omega]; exact right

end Queen75.Imbalance
