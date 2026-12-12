import Queen75.Retention
import Queen75.SmallFront
import Queen75.FullQuartic
import Queen75.LiftExclude
import Queen75.VirtualEnd

/-!
# What is still needed for the lower bound 39

Everything up to 'frontier' is an unconditional necessary condition.
'remaining_iff' identifies the exact unproved goal in terms of it.
None of these results asserts the impossibility of all 38-queen covers.
-/
namespace Queen75

def nCols (qs : List Cell) := vc qs 0 + vc qs 1
def nRows (qs : List Cell) := vr qs 0 + vr qs 1
def has20x (qs : List Cell) := vc qs 0 = 20 ∨ vc qs 1 = 20
def has20y (qs : List Cell) := vr qs 0 = 20 ∨ vr qs 1 = 20

theorem total_cols (qs : List Cell) :
    nCols qs = (vacant 75 (qs.map Prod.fst)).length := parity_lengths id _
theorem total_rows (qs : List Cell) :
    nRows qs = (vacant 75 (qs.map Prod.snd)).length := parity_lengths id _

theorem transpose_board {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs) :
    Legal 75 (qs.map Prod.swap) ∧ Dominates 75 (qs.map Prod.swap) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} ne he => ne (Prod.swap_inj.mp he)) ok.1)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (ok.2 q hq).symm
  · intro p hp
    obtain ⟨q,hq,ha⟩ := dom p.swap hp.symm
    refine ⟨q.swap,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    simp only [Attacks,Prod.fst_swap,Prod.snd_swap] at ha ⊢
    omega

theorem balanced_swap {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) : Balanced19 (qs.map Prod.swap) := by
  obtain ⟨a,b⟩ := transpose_board ok dom
  rcases profile38 a b (by simp [hk]) with good|bad
  · exact good
  have eq : (byParity squareSum (qs.map Prod.swap) 0).length =
      (byParity squareSum qs 0).length := by
    simp only [byParity,List.filter_map,List.length_map,Function.comp_def,
      squareSum,Prod.fst_swap,Prod.snd_swap]
    simp only [Nat.add_comm]
  rw [bal.1,bad.1] at eq
  contradiction

/-- A simultaneous profile of the two parity classes for one orientation. -/
structure Direction (qs : List Cell) : Prop where
  notFull : nCols qs = 40 → nRows qs ≠ 38
  notLift : has20x qs → nCols qs = 37 ∨ nCols qs = 39 →
    vr qs 0 = 19 → vr qs 1 ≠ 19
  notVirtual : nCols qs = 40 → nRows qs = 37 → ¬ has20y qs

theorem direction {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) : Direction qs := by
  constructor
  · intro hx hy
    exact Full.no_full ok dom bal hk ((total_cols qs).symm.trans hx) ((total_rows qs).symm.trans hy)
  · intro x20 hx r0 r1
    apply Lift.no_lift ok dom hk bal r0 r1 x20
    simpa only [Full.cols,Full.axis,List.length_map,← total_cols] using hx
  · intro hx hy alt
    have ny : (Full.rows qs).length = 37 := by
      simp only [Full.rows,Full.axis,List.length_map,← total_rows,hy]
    have bal2 := bal
    obtain ⟨_,_,_,u,_,v,_⟩ := bal2
    unfold nCols at hx
    rcases alt with z|z
    · exact Full.no_virtual_row ok dom bal hk (by omega) (by omega) ny 0 z
    · exact Full.no_virtual_row ok dom bal hk (by omega) (by omega) ny 1 z

/-- Three repetitions leave just these two profiles, up to transposition. -/
def Three (qs : List Cell) : Prop :=
  (nCols qs = 40 ∧ nRows qs = 37 ∧ ¬has20y qs) ∨
  (nCols qs = 39 ∧ nRows qs = 38 ∧ has20y qs) ∨
  (nRows qs = 40 ∧ nCols qs = 37 ∧ ¬has20x qs) ∨
  (nRows qs = 39 ∧ nCols qs = 38 ∧ has20x qs)

set_option maxHeartbeats 1200000 in
theorem balanced_counts {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) :
    (74 ≤ nCols qs + nRows qs ∧ nCols qs + nRows qs ≤ 77) ∧
    (nCols qs + nRows qs = 77 → Three qs) ∧
    (nCols qs + nRows qs = 75 →
      (nCols qs = 37 → has20x qs → has20y qs) ∧
      (nRows qs = 37 → has20y qs → has20x qs)) := by
  obtain ⟨a,b,c⟩ := direction ok dom hk bal
  obtain ⟨ok',dom'⟩ := transpose_board ok dom
  obtain ⟨e,f,g⟩ := direction ok' dom' (by simp [hk]) (balanced_swap ok dom hk bal)
  obtain ⟨_,_,_,u,_,v,_,w,_,y,alts⟩ := bal
  obtain ⟨p,q,_⟩ := vacancies_38 dom hk
  rw [← total_cols] at p
  rw [← total_rows] at q
  unfold Three
  simp only [nCols,nRows,has20x,has20y] at *
  have tx (i : Nat) : vc (qs.map Prod.swap) i = vr qs i := by
    simp [vc,vr,Function.comp_def]
  have ty (i : Nat) : vr (qs.map Prod.swap) i = vc qs i := by
    simp [vc,vr,Function.comp_def]
  simp only [tx,ty] at e f g
  have bound : vc qs 0 + vc qs 1 + (vr qs 0 + vr qs 1) ≤ 77 := by
    rcases alts with h|⟨x,y⟩|⟨y,x⟩
    · omega
    · exact False.elim (a x y)
    · exact False.elim (e x y)
  clear a e alts
  refine ⟨⟨by omega,bound⟩,?_,?_⟩
  · intro sum
    rcases (show vc qs 0 + vc qs 1 = 40 ∨ vc qs 0 + vc qs 1 = 39 ∨
      vr qs 0 + vr qs 1 = 40 ∨ vr qs 0 + vr qs 1 = 39 by omega) with h|h|h|h
    · exact .inl ⟨h,by omega,c h (by omega)⟩
    · refine .inr (.inl ⟨h,by omega,?_⟩)
      have m := b (by omega) (.inr h)
      omega
    · exact .inr (.inr (.inl ⟨h,by omega,g h (by omega)⟩))
    · refine .inr (.inr (.inr ⟨h,by omega,?_⟩))
      have m := f (by omega) (.inr h)
      omega
  · intro sum
    constructor
    · intro h t
      have m := b t (.inl h)
      omega
    · intro h t
      have m := f t (.inl h)
      omega

/-- Any 38-queen dominating set uses at least 73 distinct lines among
its occupied rows and occupied columns. Equivalently it has at most
three repeated occurrences across the two directions. -/
theorem at_most_three_repeats {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) :
    (vacant 75 (qs.map Prod.fst)).length + (vacant 75 (qs.map Prod.snd)).length ≤ 77 := by
  rw [← total_cols,← total_rows]
  rcases profile38 ok dom hk with b|e
  · exact (balanced_counts ok dom hk b).1.2
  · unfold nCols nRows
    rcases e with ⟨_,_,_,_,h|h⟩ <;> omega

theorem no_40_by_38 {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (nx : (vacant 75 (qs.map Prod.fst)).length = 40)
    (ny : (vacant 75 (qs.map Prod.snd)).length = 38) : False := by
  have := at_most_three_repeats ok dom hk
  omega

theorem at_three {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (h : nCols qs + nRows qs = 77) : Balanced19 qs ∧ Three qs := by
  rcases profile38 ok dom hk with b|e
  · exact ⟨b,(balanced_counts ok dom hk b).2.1 h⟩
  · unfold nCols nRows at h
    rcases e with ⟨_,_,_,_,hh|hh⟩ <;> omega

/-- Each disjunct below is a necessary condition for an as-yet
unexcluded class. It does not claim that such a board exists. -/
def Branch (qs : List Cell) : Prop :=
  (Exceptional18 qs ∧ ∃ ts a, (ts = qs ∨ ts = qs.map Prod.swap) ∧
    Legal 75 ts ∧ Dominates 75 ts ∧ ts.length = 38 ∧ Imbalance.FirstAxis ts a) ∨
  (Balanced19 qs ∧
    ((nCols qs + nRows qs = 77 ∧ Three qs) ∨
     nCols qs + nRows qs = 76 ∨
     (74 ≤ nCols qs + nRows qs ∧ nCols qs + nRows qs ≤ 75 ∧
       (∀ a b, Spacing.score qs 0 a b ≤ 33 ∧ Spacing.score qs 1 a b ≤ 33) ∧
       (nCols qs + nRows qs = 75 →
         (nCols qs = 37 → has20x qs → has20y qs) ∧
         (nRows qs = 37 → has20y qs → has20x qs)) ∧
       ((has20x qs ∨ has20y qs) ∨ (¬has20x qs ∧ ¬has20y qs ∧ SmallCase qs)))))

theorem frontier {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : Branch qs := by
  rcases profile38 ok dom hk with b|e
  · obtain ⟨⟨lo,hi⟩,triple,one⟩ := balanced_counts ok dom hk b
    refine .inr ⟨b,?_⟩
    by_cases h : nCols qs + nRows qs = 77
    · exact .inl ⟨h,triple h⟩
    by_cases k : nCols qs + nRows qs = 76
    · exact .inr (.inl k)
    have ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75 := by
      unfold nCols nRows at *
      omega
    refine .inr (.inr ⟨lo,by omega,mod_three_one_repeat ok dom b ht,one,?_⟩)
    by_cases u : has20x qs ∨ has20y qs
    · exact .inl u
    · have hx : ¬has20x qs := fun f => u (.inl f)
      have hy : ¬has20y qs := fun f => u (.inr f)
      refine .inr ⟨hx,hy,small_front ok dom b ?_ ht⟩
      unfold has20x at hx
      unfold has20y at hy
      omega
  · exact .inl ⟨e,Imbalance.orient_exceptional ok dom hk e⟩

/-- The remaining task is universally quantified over legal placements.
Proving this predicate is necessary and sufficient for the desired lower
bound. In particular, the result below does not supply a proof of it. -/
def Remaining : Prop :=
  ∀ qs : List Cell, Legal 75 qs → qs.length = 38 → Dominates 75 qs → Branch qs → False

theorem remaining_iff : IsDominationNumber 75 39 ↔ Remaining := by
  rw [exact_iff_no38]
  constructor
  · intro h qs ok hk dom _
    exact h ⟨qs,ok,hk,dom⟩
  · rintro h ⟨qs,ok,hk,dom⟩
    exact h qs ok hk dom (frontier ok dom hk)

end Queen75
