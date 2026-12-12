import Queen75.ExShape

/-!
# The middle bands in Part I.8

Twenty distinct coordinates of a fixed parity have radius at least 19.
For the stronger lower bounds we cover one whole parity of board lines
by its middle band, its possible inner coordinates and the nine blue
queens of the relevant parity. Counting this union allows repetitions
and includes possible adjoined coordinates.
-/
namespace Queen75.Imbalance
open Queen75.Spacing Queen75.ZI
variable {qs : List Cell} {a b A F : Int}

private theorem min_radius {xs ys ls : List Int} {r : Int}
    (w : WideSymm xs ys ls r (r-1)) (nd : xs.Nodup) (len : xs.length = 20) : 19 ≤ r := by
  by_cases hr : 19 ≤ r
  · exact hr
  let small := (List.range 19).map (fun n : Nat => 2*(n:Int)-18+r%2)
  have sub : xs ⊆ small := by
    intro z hz
    have hp := w.column_parity hz
    have hb := w.boundX z hz
    exact List.mem_map.mpr ⟨((z+18-r%2)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  have bad := size_subset nd sub
  rw [len,show small.length=19 by simp [small]] at bad
  omega

private theorem long_band {xs ys ls : List Int} {r : Int}
    (w : WideSymm xs ys ls r (r-1)) (hr : 19 ≤ r) (len : ls.length = 18) (z : Int) :
    z ∈ xs ↔ z%2 = r%2 ∧ r-18 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ r := by
  rw [w.column_iff,len,show r-(r-1)=1 by omega]
  simp only [Int.mul_one]
  constructor
  · rintro (h|h|⟨j,hj,h⟩) <;> omega
  · intro h
    by_cases top : z=r ∨ z= -r
    · exact top.imp_right Or.inl
    right
    right
    exact ⟨((r-(z.natAbs:Int)-2)/2).toNat,by omega,by omega⟩

private theorem short_band {xs ys ls : List Int} {r : Int}
    (w : WideSymm xs ys ls r (r-1)) (hr : 19 ≤ r) (len : ls.length = 18) (z : Int) :
    z ∈ ys ↔ z%2 ≠ r%2 ∧ r-17 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ r-1 := by
  rw [w.row_iff,len,show r-(r-1)=1 by omega]
  simp only [Int.mul_one]
  constructor
  · rintro ⟨j,hj,h⟩; omega
  · intro h
    exact ⟨((r-(z.natAbs:Int)-1)/2).toNat,by omega,by omega⟩

private theorem a19 (h : Shape qs a b A F 1) : 19 ≤ A :=
  min_radius h.left h.common.first.nx h.common.first.xLen

private theorem f19 (h : Shape qs a b A F 1) : 19 ≤ F :=
  min_radius h.right (nd_distinct _) h.dl

theorem Shape.parity (h : Shape qs a b A F 1) : A%2 = a%2 ∧ F%2 ≠ b%2 ∧ A%2 = F%2 := by
  have p := h.common.first.px _ h.left.maxX
  have q := h.common.first.pc _ h.right.maxY
  have o := h.common.opposite
  omega

theorem Shape.x_iff (h : Shape qs a b A F 1) (z : Int) :
    z ∈ X qs a ↔ z%2 = A%2 ∧ A-18 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ A :=
  long_band h.left (a19 h) h.common.kLen z

theorem Shape.d_iff (h : Shape qs a b A F 1) (z : Int) :
    z ∈ Dwide qs b ↔ z%2 = F%2 ∧ F-18 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ F :=
  long_band h.right (f19 h) h.common.kLen z

theorem Shape.c_iff (h : Shape qs a b A F 1) (z : Int) :
    z ∈ C qs a ↔ z%2 ≠ F%2 ∧ F-17 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ F-1 :=
  short_band h.right (f19 h) h.common.kLen z

theorem Shape.y_iff (h : Shape qs a b A F 1) (z : Int) :
    z ∈ Y qs b ↔ z%2 ≠ A%2 ∧ A-17 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ A-1 :=
  short_band h.left (a19 h) h.common.kLen z

private theorem real_pair (h : Shape qs a b A F 1) {z w : Int}
    (hz : z ∈ Dwide qs b) (hw : w ∈ Dwide qs b) (ne : z ≠ w) :
    z ∈ Dreal qs b ∨ w ∈ Dreal qs b := by
  by_cases h₁ : z ∈ Dreal qs b
  · exact .inl h₁
  by_cases h₂ : w ∈ Dreal qs b
  · exact .inr h₂
  have nd : (z :: w :: Dreal qs b).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ne,h₁],List.nodup_cons.mpr ⟨h₂,h.common.nd⟩⟩
  have sub : z :: w :: Dreal qs b ⊆ Dwide qs b := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hm
    · exact hz
    · exact hw
    · exact mem_mirror.mpr (.inl hm)
  have bad := size_subset nd sub
  rw [List.length_cons,List.length_cons,Dreal,List.length_map,h.dl] at bad
  have := h.common.first.dLen
  omega

private theorem real_bound {z : Int} (hz : z ∈ Dreal qs b) :
    -37 ≤ z+b ∧ z+b ≤ 37 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have := shifted_range hu
  omega

/-- At least one member of each pair of consecutive outer rows is real.
Both extreme columns of the first class are real. -/
theorem Shape.offset (h : Shape qs a b A F 1) :
    A+a ≤ 36 ∧ A-a ≤ 36 ∧ F+b ≤ 39 ∧ F-b ≤ 39 := by
  have c := h.common.first
  have xp := shifted_range h.left.maxX
  have xn := shifted_range (c.xSym _ h.left.maxX)
  have f := f19 h
  have pos := real_pair h h.right.maxX ((h.d_iff (F-2)).mpr (by omega)) (by omega)
  have neg := real_pair h ((h.d_iff (-F)).mpr (by omega))
    ((h.d_iff (2-F)).mpr (by omega)) (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · rcases pos with m|m <;> have := real_bound m <;> omega
  · rcases neg with m|m <;> have := real_bound m <;> omega

private theorem f38 (h : Shape qs a b A F 1) : F ≤ 38 := by
  obtain ⟨_,_,p,n⟩ := h.offset
  by_cases zero : b=0
  · rcases mem_mirror.mp h.right.maxX with m|m <;> have := real_bound m <;> omega
  · omega


private theorem red_radius (h : Shape qs a b A F 1) {q:Cell} (hq:q∈qs) (hp:(q.1+q.2)%2=0) :
    ((shift (37+a) q.1).natAbs : Int) ≤ 17 ∧ ((shift (37+b) q.2).natAbs : Int) ≤ 17 := by
  have mem : q ∈ colour qs 0 := List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr hp⟩
  have redmem : move (37+a) (37+b) q ∈ red qs a b := List.mem_map.mpr ⟨q,mem,rfl⟩
  have hs := (h.red_constraints redmem).2.2
  simp only [move] at hs
  omega

private theorem cap {r c:Int} {p:Nat} {w:List Int} (f:Cell → Nat)
    (nine : (cellGroup qs 1 0).length=9) (hr : 19 ≤ r)
    (hl : w.length=20)
    (hband : ∀ z : Int, z ∈ w ↔ z%2 = r%2 ∧ r-18 ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ r)
    (par : ∀ i:Nat, i%2=p → shift (37+c) i % 2 = r%2)
    (vac : ∀ i∈linesOf (qs.map f) p, shift (37+c) i ∈ w)
    (occ : ∀ q∈qs, f q %2 = p → q∈cellGroup qs 1 0 ∨ ((shift (37+c) (f q)).natAbs:Int) ≤17) :
    ((byParity id (List.range 75) p).length : Int) ≤ r+10 := by
  let inner := (List.range (r-19).toNat).map fun i : Nat => 20-r+2*(i:Int)
  let blueLines := (cellGroup qs 1 0).map (fun q => shift (37+c) (f q))
  let all := (byParity id (List.range 75) p).map (shift (37+c))
  have nd : all.Nodup := by
    have n : (byParity id (List.range 75) p).Nodup := List.nodup_range.sublist List.filter_sublist
    unfold all
    rw [List.Nodup,List.pairwise_map]
    exact n.imp (by intro x y ne eq; unfold shift at eq; omega)
  have sub : all ⊆ w ++ (blueLines ++ inner) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    have hp : i%2=p := beq_iff_eq.mp he
    apply List.mem_append.mpr
    by_cases ho : i ∈ qs.map f
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
      rcases occ q hq hp with hq'|small
      · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,hq',rfl⟩)))
      have pa := par _ hp
      by_cases m : shift (37+c) (f q) ∈ w
      · exact .inl m
      have miss := mt (hband _).mpr m
      exact .inr (List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨((shift (37+c) (f q) + r - 20)/2).toNat,List.mem_range.mpr (by omega),by omega⟩)))
    · exact .inl (vac _ (List.mem_filter.mpr ⟨vacant_mem.mpr ⟨List.mem_range.mp hm,ho⟩,he⟩))
  have b := size_subset nd sub
  simp only [all,inner,blueLines,List.length_map,List.length_append,List.length_range,nine,hl] at b
  omega

theorem Shape.bounds (h : Shape qs a b A F 1) :
    27 ≤ A ∧ A ≤ 36 ∧ 28 ≤ F ∧ F ≤ 38 ∧ A%2 = F%2 := by
  have nine : (cellGroup qs 1 0).length=9 := by
    have o := h.common.first.orient
    obtain ⟨_,_,_,_,alt⟩ := h.common.first.profile
    omega
  have h₁ := cap (p:=1) (c:=a) Prod.fst nine (a19 h) h.common.first.xLen h.x_iff
    (by intro i hi; have := h.parity; unfold shift; omega)
    (fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩)
    (by
      intro q hq hp
      change q.1%2=1 at hp
      by_cases hc : q.2%2=0
      · left
        simp only [cellGroup,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
        exact ⟨hq,hp,hc⟩
      · exact .inr (red_radius h hq (by omega)).1)
  have h₂ := cap (p:=0) (c:=b) Prod.snd nine (f19 h) h.dl h.d_iff
    (by intro i hi; have := h.parity; unfold shift; omega)
    (by
      intro i hi
      have m : shift 37 i ∈ D0 qs := List.mem_map.mpr ⟨i,hi,rfl⟩
      exact mem_mirror.mpr (.inl (List.mem_map.mpr ⟨_,m,by unfold shift; omega⟩)))
    (by
      intro q hq hp
      change q.2%2=0 at hp
      by_cases hc : q.1%2=1
      · left
        simp only [cellGroup,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
        exact ⟨hq,hc,hp⟩
      · exact .inr (red_radius h hq (by omega)).2)
  rw [show (byParity id (List.range 75) 1).length=37 by decide] at h₁
  rw [show (byParity id (List.range 75) 0).length=38 by decide] at h₂
  have := h.offset
  have := f38 h
  have := h.parity
  omega

end Queen75.Imbalance
