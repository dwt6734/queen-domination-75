import Queen75.FortyOptions

/-!
# Radius pools for a translated square with one missing row

Positions are packed with offset 112. Translating the full row mask
by d keeps the same label mask available for every possible deletion.
-/
namespace Queen75.Lift
open Queen75.Radii Queen75.Forty.Extreme

private def shifted (zs : List Nat) (d : Int) : Nat :=
  (pack (signs zs) >>> (-d).toNat) <<< d.toNat

/-- Permit at most one missing bit among the twenty rows. -/
def rough (zs : List Nat) (hs : List Int) (d : Int) : List Nat :=
  let m := shifted zs d
  let v := pack hs
  pool.filter fun w =>
    let missed := m ^^^ (m &&& covers v w)
    (missed &&& (missed-1)) == 0

/-- Only the specified deleted row may remain uncovered. -/
def tight (zs : List Nat) (hs : List Int) (d k : Int) : List Nat :=
  let m := shifted zs d
  let v := pack hs
  let deleted := 1 <<< slot (k+d)
  pool.filter fun w => (m &&& (covers v w ||| deleted)) == m

private theorem packed (xs : List Int) (i : Nat) :
    (pack xs).testBit i = true ↔ ∃ x ∈ xs, slot x = i := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    change ((1 <<< slot x) ||| pack xs).testBit i = true ↔ _
    rw [Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    simp

private theorem shifted_row {zs : List Nat} {d : Int} {i : Nat}
    (bz : ∀ z ∈ signs zs, -37 ≤ z ∧ z ≤ 37)
    (bit : (shifted zs d).testBit i = true) :
    ∃ z ∈ signs zs, slot (z+d) = i := by
  rw [shifted,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq,packed] at bit
  obtain ⟨hi,z,hz,e⟩ := bit
  have := bz z hz
  refine ⟨z,hz,?_⟩
  unfold slot at e ⊢
  omega

private theorem covered_row {hs : List Int} {t : Int} {w : Nat}
    (bh : ∀ y ∈ hs, -74 ≤ y ∧ y ≤ 74) (bt : -111 ≤ t)
    (hit : t-w ∈ hs ∨ t+w ∈ hs) :
    (covers (pack hs) w).testBit (slot t) = true := by
  rw [covers,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rcases hit with hm|hp
  · left
    have := bh _ hm
    rw [Bool.and_eq_true,decide_eq_true_eq,packed]
    unfold slot
    exact ⟨by omega,_,hm,by omega⟩
  · right
    rw [packed]
    exact ⟨_,hp,by unfold slot; omega⟩

private theorem one_bit {m j : Nat} (single : ∀ i, m.testBit i = true → j = i) :
    m &&& (m-1) = 0 := by
  by_cases ok : m.testBit j = true
  · have eq : m = 2^j := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow]
      by_cases h : j = i
      · subst i
        simp [ok]
      · simp [h,show m.testBit i ≠ true from fun e => h (single i e)]
    rw [eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  · have eq : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have ne : m.testBit i ≠ true := fun e => ok ((single i e).symm ▸ e)
      simp [ne]
    rw [eq]
    rfl

private theorem masks {m v j : Nat}
    (ok : ∀ i, m.testBit i = true → v.testBit i = true ∨ j = i) :
    ((m ^^^ (m &&& v)) &&& ((m ^^^ (m &&& v))-1)) = 0 ∧
      m &&& (v ||| (1 <<< j)) = m := by
  constructor
  · apply one_bit (j:=j)
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_and] at hi
    by_cases h : m.testBit i = true
    · exact (ok i h).resolve_left (by intro e; simp [h,e] at hi)
    · simp [h] at hi
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
    by_cases h : m.testBit i = true
    · rcases ok i h with hv|eq
      · simp [hv]
      · simp [eq]
    · simp [h]

/-- Every actual odd radius survives both the preliminary test and the
test for the given deletion. The deleted position need not be occupied. -/
theorem mem_masks {zs : List Nat} {hs : List Int} {d k : Int} {w : Nat}
    (bd : -74 ≤ d ∧ d ≤ 74) (bz : ∀ z ∈ signs zs, -37 ≤ z ∧ z ≤ 37)
    (bh : ∀ y ∈ hs, -74 ≤ y ∧ y ≤ 74) (bw : w ≤ 37) (ow : w%2=1)
    (cov : ∀ z ∈ signs zs, z ≠ k → z+d-w ∈ hs ∨ z+d+w ∈ hs) :
    w ∈ rough zs hs d ∧ w ∈ tight zs hs d k := by
  have wp : w ∈ pool :=
    List.mem_map.mpr ⟨w/2,List.mem_range.mpr (by omega),by omega⟩
  have hits (i : Nat) (hi : (shifted zs d).testBit i = true) :
      (covers (pack hs) w).testBit i = true ∨ slot (k+d) = i := by
    obtain ⟨z,hz,rfl⟩ := shifted_row bz hi
    by_cases e : z = k
    · exact .inr (by rw [e])
    · have := bz z hz
      exact .inl (covered_row bh (by omega) (cov z hz e))
  have hm := masks hits
  exact ⟨List.mem_filter.mpr ⟨wp,beq_iff_eq.mpr hm.1⟩,
    List.mem_filter.mpr ⟨wp,beq_iff_eq.mpr hm.2⟩⟩

end Queen75.Lift
