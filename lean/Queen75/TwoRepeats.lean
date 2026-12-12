import Queen75.LiftBoth
import Queen75.NineteenEnd
import Queen75.FortyEnd
import Queen75.RepeatCount

/-!
# Consequences for arbitrary 38-queen placements

A repeated occurrence is counted once for each queen after the first
on an occupied line. Both directions contribute. The result here
excludes every placement with three or more repeated occurrences.
-/
namespace Queen75

theorem no_40_cols {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (hx : nCols qs = 40) : False := by
  have bal := balanced38 ok dom hk
  have hy : nRows qs = 37 := by
    have u := (balanced_counts ok dom hk bal).1.2
    have v := (vacancies_38 dom hk).2.1
    rw [← total_rows] at v
    omega
  have no := (direction ok dom hk bal).notVirtual hx hy
  obtain ⟨_,_,_,u,_,v,_,w,_,y,_⟩ := balanced38 ok dom hk
  unfold nCols at hx
  unfold nRows at hy
  unfold has20y at no
  have r : ∃ j : Nat, j ≤ 1 ∧ vr qs j = 19 ∧ vr qs (1-j) = 18 := by
    by_cases l : vr qs 0 = 19
    · exact ⟨0,by decide,l,by simp only [Nat.reduceSub]; omega⟩
    · exact ⟨1,by decide,by omega,by simp only [Nat.reduceSub]; omega⟩
  obtain ⟨j,ij,r,s⟩ := r
  obtain ⟨a,b,p⟩ := Forty.board_pair dom bal hk ij (by omega) (by omega) r s
  exact p.impossible ok

theorem repeats_le_two {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : repeats qs ≤ 2 := by
  have le := repeats_le_three ok dom hk
  by_cases h : repeats qs = 3
  · exfalso
    obtain ⟨ok',dom'⟩ := transpose_board ok dom
    have lk : (qs.map Prod.swap).length = 38 := by simp [hk]
    have sx : nCols (qs.map Prod.swap) = nRows qs := by
      simp [nCols,nRows,vc,vr,Function.comp_def]
    have sy : nRows (qs.map Prod.swap) = nCols qs := by
      simp [nCols,nRows,vc,vr,Function.comp_def]
    rcases (three_profile ok dom hk h).2 with ⟨a,_⟩|⟨a,b,_⟩|⟨a,_⟩|⟨a,b,_⟩
    · exact no_40_cols ok dom hk a
    · exact no_39_by_38 ok dom hk a b
    · exact no_40_cols ok' dom' lk (sx.trans a)
    · exact no_39_by_38 ok' dom' lk (sx.trans a) (sy.trans b)
  · omega

theorem used_at_least_74 {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) :
    74 ≤ usedCount (qs.map Prod.fst) + usedCount (qs.map Prod.snd) := by
  have := repeats_le_two ok dom hk
  unfold repeats at this
  omega

theorem no_39_by_37_with_20 {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length=38)
    (nx : nCols qs = 39) (ny : nRows qs = 37) (y : has20y qs) : False := by
  have x : (Full.cols qs).length = 39 := by
    simp only [Full.cols,Full.axis,List.length_map,← total_cols,nx]
  have r : (Full.rows qs).length = 37 := by
    simp only [Full.rows,Full.axis,List.length_map,← total_rows,ny]
  rcases y with h|h
  · exact Full.no39_37 ok dom (balanced38 ok dom hk) hk x r 0 h
  · exact Full.no39_37 ok dom (balanced38 ok dom hk) hk x r 1 h

/-- The longer axis of vacancies is placed first. -/
def Reduced (qs : List Cell) : Prop :=
  Balanced19 qs ∧
    ((nCols qs = 39 ∧ nRows qs = 37 ∧ ¬has20y qs) ∨
     (nCols qs = 38 ∧ nRows qs = 38 ∧ (has20x qs ↔ has20y qs)) ∨
     (nRows qs = 37 ∧ (nCols qs = 37 ∨ nCols qs = 38) ∧
       (nCols qs = 38 → has20y qs → has20x qs) ∧
       (nCols qs = 37 → zeroPairs (vc qs 1) (vr qs 1) ∨ zeroPairs (vr qs 1) (vc qs 1)) ∧
       (∀ a b, Spacing.score qs 0 a b ≤ 33 ∧ Spacing.score qs 1 a b ≤ 33) ∧
       (¬has20x qs → ¬has20y qs → SmallCase qs)))

theorem reduce_ordered {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) (order : nRows qs ≤ nCols qs) :
    Reduced qs := by
  have bal := balanced38 ok dom hk
  refine ⟨bal,?_⟩
  have lo := (vacancies_38 dom hk).2.1
  rw [← total_rows] at lo
  have u := repeats_le_two ok dom hk
  have sum := repeat_formula hk
  by_cases big : nCols qs = 39
  · have r : nRows qs = 37 := by omega
    exact .inl ⟨big,r,no_39_by_37_with_20 ok dom hk big r⟩
  by_cases eq : nRows qs = 38
  · have nx : nCols qs = 38 := by omega
    refine .inr (.inl ⟨nx,eq,?_⟩)
    obtain ⟨_,_,_,u,_,v,_,w,_,y,_⟩ := balanced38 ok dom hk
    unfold nCols at nx
    unfold nRows at eq
    constructor
    · intro x
      apply Classical.byContradiction
      intro no
      unfold has20y at no
      exact no_twenty_by_nineteens ok dom hk (by omega) (by omega) x
    · intro y20
      apply Classical.byContradiction
      intro no
      unfold has20x at no
      obtain ⟨ok',dom'⟩ := transpose_board ok dom
      have c : vc qs 0 = 19 ∧ vc qs 1 = 19 := by omega
      have h₀ : vr (qs.map Prod.swap) 0 = 19 := by
        simpa [vr,vc,Function.comp_def] using c.1
      have h₁ : vr (qs.map Prod.swap) 1 = 19 := by
        simpa [vr,vc,Function.comp_def] using c.2
      exact no_twenty_by_nineteens ok' dom' (by simp [hk]) h₀ h₁ (by
        simpa [vc,has20y,vr,Function.comp_def] using y20)
  have r : nRows qs = 37 := by omega
  have n : nCols qs = 37 ∨ nCols qs = 38 := by omega
  have ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75 := by
    unfold nCols at n
    unfold nRows at r
    omega
  refine .inr (.inr ⟨r,n,?_,?_,mod_three_one_repeat ok dom bal ht,?_⟩)
  · intro e
    exact (balanced_counts ok dom hk bal).2.2 (by omega) |>.2 r
  · intro e
    exact zero_profile hk (by omega) bal
  · intro x y
    exact small_front ok dom bal ⟨fun f => x (.inl f),fun f => x (.inr f),
      fun f => y (.inl f),fun f => y (.inr f)⟩ ht

theorem orient38 {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) :
    ∃ ts, (ts = qs ∨ ts = qs.map Prod.swap) ∧ Legal 75 ts ∧ ts.length = 38 ∧
      Dominates 75 ts ∧ Reduced ts := by
  rcases Nat.le_total (nRows qs) (nCols qs) with h|h
  · exact ⟨qs,.inl rfl,ok,hk,dom,reduce_ordered ok dom hk h⟩
  obtain ⟨u,v⟩ := transpose_board ok dom
  have l : (qs.map Prod.swap).length = 38 := by simp [hk]
  refine ⟨_,.inr rfl,u,l,v,reduce_ordered u v l ?_⟩
  simpa [nRows,nCols,vc,vr,Function.comp_def] using h

/-- The universally quantified proposition still needed. -/
def Unresolved : Prop :=
  ∀ qs : List Cell, Legal 75 qs → qs.length = 38 → Dominates 75 qs → Reduced qs → False

theorem exact_iff_unresolved : IsDominationNumber 75 39 ↔ Unresolved := by
  rw [exact_iff_no38]
  constructor
  · intro h qs ok hk dom _
    exact h ⟨qs,ok,hk,dom⟩
  · rintro h ⟨qs,ok,hk,dom⟩
    obtain ⟨ts,_,u,l,v,r⟩ := orient38 ok dom hk
    exact h ts u l v r

end Queen75
