import Queen75.Moments
import Queen75.Orthodox
import Queen75.CrossLines
import Queen75.AllOdd
import Queen75.AppendixA
import Queen75.Reduction

/-! Combine the conditional reductions with the proved interpolation
and concentrated-placement theorems. There are no moment or profile
hypotheses in the board statement. -/
namespace Queen75

theorem no_orthodox {qs : List Cell} (hb : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (orth : (vc qs 0 = 0 ∨ vc qs 1 = 0) ∧ (vr qs 0 = 0 ∨ vr qs 1 = 0)) :
    False := by
  rcases orthodox_split Interp.even_tight hb dom hk orth with ⟨hx,hy⟩ |
    ⟨ts,_,ht,hd,hn,hx,hy⟩ | ⟨q,rs,_,hb',hd',hr,core,_,_⟩
  · exact no_all_odd hb dom hk hx hy
  · exact no_mixed_lines ht hd hn hx hy
  · exact no_even_core hb' hd' hr core

theorem profile38 {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : Balanced19 qs ∨ Exceptional18 qs := by
  have h := colour_alternatives dom hk
  change ((vc qs 0 = 0 ∨ vc qs 1 = 0) ∧ (vr qs 0 = 0 ∨ vr qs 1 = 0)) ∨ _ at h
  rcases h with h|⟨_,_,_,_,a,_,b,_,c,_,d,_⟩
  · exact False.elim (no_orthodox ok dom hk h)
  · exact profile_of_mixed Interp.cov18 Interp.even_tight dom hk
      (Nat.lt_of_lt_of_le (by decide) a) (Nat.lt_of_lt_of_le (by decide) b)
      (Nat.lt_of_lt_of_le (by decide) c) (Nat.lt_of_lt_of_le (by decide) d)

/-- Unconditional alternatives for the domination number. -/
theorem exact_alternatives : IsDominationNumber 75 38 ∨ IsDominationNumber 75 39 := by
  by_cases h : HasCover 75 38
  · exact .inl ⟨h,fun _ c => lower38 c⟩
  · exact .inr (exact_iff_no38.mpr h)

/-- A cover must place at most ten queens on the 37 by 37
sublattice with both centred coordinates even. -/
theorem at_most_ten {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : (cellGroup qs 1 1).length ≤ 10 := by
  rcases profile38 ok dom hk with h|h
  · obtain ⟨g0,g1,a,b,c,d,e,f,g,j,_⟩ := h
    obtain ⟨u,v⟩ := group_lengths qs
    obtain ⟨m,n,o,p⟩ := occupancy_bounds qs
    omega
  · exact Nat.le_trans (Nat.le_of_eq h.2.2.1) (by decide)
end Queen75
