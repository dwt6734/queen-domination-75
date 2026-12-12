import Queen75.Reduction

/-!
# Queen domination on a bounded board with indexed placements

A placement supplies a square for each index. Different indices may
occupy the same square. A queen dominates its own square as well as
those in its column, row, and either diagonal. Diagonal membership
uses equality of the two absolute coordinate differences.
-/
namespace Queen75.Standard

abbrev Square := Fin 75 × Fin 75

/-- Natural-number subtraction truncates at zero, so the two terms
sum to the unsigned distance between the coordinates. -/
def absDiff (a b : Nat) : Nat := (a-b) + (b-a)

def Attacks (q p : Square) : Prop :=
  q.1 = p.1 ∨ q.2 = p.2 ∨
    absDiff q.1.val p.1.val = absDiff q.2.val p.2.val

def Dominates {k : Nat} (f : Fin k → Square) : Prop :=
  ∀ p : Square, ∃ i : Fin k, Attacks (f i) p

def Exact (n : Nat) : Prop :=
  (∃ f : Fin n → Square, Dominates f) ∧
  ∀ k : Nat, ∀ f : Fin k → Square, Dominates f → n ≤ k

def toCell (p : Square) : Cell := (p.1.val,p.2.val)

theorem attacks_iff (q p : Square) :
    Attacks q p ↔ Queen75.Attacks (toCell q) (toCell p) := by
  simp only [Attacks,Fin.ext_iff,absDiff,Queen75.Attacks,toCell]
  omega

private def distinct : List Cell → List Cell
  | [] => []
  | q::qs => if q ∈ qs then distinct qs else q :: distinct qs

private theorem mem_distinct {q : Cell} {qs : List Cell} :
    q ∈ distinct qs ↔ q ∈ qs := by
  induction qs with
  | nil => simp [distinct]
  | cons a qs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun m => m.elim (fun e => e.symm ▸ h) id⟩
    · simp only [List.mem_cons,ih]

private theorem nodup_distinct (qs : List Cell) : (distinct qs).Nodup := by
  induction qs with
  | nil => exact List.nodup_nil
  | cons q qs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun e => h (mem_distinct.mp e),ih⟩

/-- The occupied squares, with coincident queens counted once. -/
def support {k : Nat} (f : Fin k → Square) : List Cell :=
  distinct (List.ofFn (fun i => toCell (f i)))

theorem mem_support {k : Nat} {f : Fin k → Square} {q : Cell} :
    q ∈ support f ↔ ∃ i : Fin k, toCell (f i) = q :=
  mem_distinct.trans List.mem_ofFn

theorem support_length {k : Nat} (f : Fin k → Square) :
    (support f).length ≤ k := by
  let l := List.ofFn fun i => toCell (f i)
  have sub : distinct l ⊆ l := fun _ h => mem_distinct.mp h
  exact Nat.le_trans (size_subset (nodup_distinct l) sub) (Nat.le_of_eq List.length_ofFn)

/-- The conversion to a legal list never enlarges a placement. -/
theorem to_cover {k : Nat} {f : Fin k → Square} (h : Dominates f) :
    HasCover 75 (support f).length := by
  refine ⟨support f,⟨nodup_distinct _,?_⟩,rfl,?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := mem_support.mp hq
    exact ⟨(f i).1.isLt,(f i).2.isLt⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    let p : Square := (⟨x,hx⟩,⟨y,hy⟩)
    obtain ⟨i,hit⟩ := h p
    exact ⟨toCell (f i),mem_support.mpr ⟨i,rfl⟩,(attacks_iff _ p).mp hit⟩

/-- Every legal list yields a function with precisely its original length. -/
def indexed {qs : List Cell} (ok : Legal 75 qs) (i : Fin qs.length) : Square :=
  let q := qs.get i
  let onBoard := ok.2 q (List.get_mem _ _)
  (⟨q.1,onBoard.1⟩,⟨q.2,onBoard.2⟩)

theorem indexed_dominates {qs : List Cell} (ok : Legal 75 qs)
    (h : Queen75.Dominates 75 qs) : Dominates (indexed ok) := by
  intro p
  obtain ⟨q,hq,hit⟩ := h (toCell p) ⟨p.1.isLt,p.2.isLt⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  exact ⟨i,(attacks_iff _ _).mpr hit⟩

theorem from_cover {k : Nat} (h : HasCover 75 k) :
    ∃ f : Fin k → Square, Dominates f := by
  obtain ⟨qs,ok,rfl,dom⟩ := h
  exact ⟨indexed ok,indexed_dominates ok dom⟩

/-- Coincident queens cannot change the minimum. -/
theorem exact_iff {n : Nat} : Exact n ↔ IsDominationNumber 75 n := by
  constructor
  · rintro ⟨⟨f,h⟩,lower⟩
    have c := to_cover h
    obtain ⟨g,cg⟩ := from_cover c
    have e := Nat.le_antisymm (support_length f) (lower _ g cg)
    rw [e] at c
    refine ⟨c,?_⟩
    intro k hk
    obtain ⟨a,ha⟩ := from_cover hk
    exact lower k a ha
  · intro h
    exact ⟨from_cover h.1,fun _ f hf => Nat.le_trans (h.2 _ (to_cover hf)) (support_length f)⟩

def queens39 : Fin 39 → Square := indexed legal_witness

theorem upper : Dominates queens39 := indexed_dominates legal_witness covers_witness

theorem lower_distinct (h : IsDominationNumber 75 39)
    {k : Nat} {f : Fin k → Square} (cover : Dominates f) :
    39 ≤ (support f).length :=
  h.2 _ (to_cover cover)

theorem lower (h : IsDominationNumber 75 39) {k : Nat} {f : Fin k → Square}
    (cover : Dominates f) : 39 ≤ k :=
  Nat.le_trans (lower_distinct h cover) (support_length f)

theorem exact_iff_no38 : Exact 39 ↔ ¬ ∃ f : Fin 38 → Square, Dominates f := by
  constructor
  · rintro h ⟨f,hf⟩
    have := h.2 _ f hf
    omega
  · intro h
    exact exact_iff.mpr (Queen75.exact_iff_no38.mpr (fun c => h (from_cover c)))

end Queen75.Standard
