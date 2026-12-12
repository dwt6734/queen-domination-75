import Queen75.LargeSquare

/-!
# Entry to the final small-grid cases

The selected 19 by 19 product splits into two main types with a common
reflection on the two axes, and a third type with unequal label counts.
The third type requires distinct occupied rows and distinct occupied
columns.
-/
namespace Queen75

def SmallCase (qs : List Cell) : Prop :=
  ∃ i j a b, SelectedGrid qs i j ∧ Four.Split qs i j a b ∧
    ((∃ p q, Large.Nine qs i j a b p q) ∨
     (∃ p q, Large.Ten qs i j a b p q) ∨
     ((qs.map Prod.fst).Nodup ∧ (qs.map Prod.snd).Nodup ∧
       (((Large.D qs a b).length = 9 ∧ (Large.S qs a b).length = 11) ∨
        ((Large.D qs a b).length = 11 ∧ (Large.S qs a b).length = 9))))

theorem small_front {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (h : Balanced19 qs)
    (small : vc qs 0 ≠ 20 ∧ vc qs 1 ≠ 20 ∧ vr qs 0 ≠ 20 ∧ vr qs 1 ≠ 20)
    (ht : vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75) : SmallCase qs := by
  obtain ⟨i,j,sel⟩ := select_final_grid ok dom h small ht
  obtain ⟨a,b,sp⟩ := Four.selected_mod_four sel
  refine ⟨i,j,a,b,sel,sp,?_⟩
  rcases sp.counts with ⟨_,⟨d,s⟩|⟨d,s⟩⟩ | ⟨_,unequal⟩
  · exact .inl (Large.nine sel sp d s)
  · exact .inr (.inl (Large.ten sel sp d s))
  · refine .inr (.inr ?_)
    have noRepeat (rep : vc qs j = 19 ∨ vr qs i = 19) : False := by
      have eq := (Four.repeated_split sel sp rep).2.1
      omega
    rcases sel.profile with ⟨_,_,nx,ny⟩|⟨x,_⟩|⟨_,y,_⟩
    · exact ⟨nx,ny,unequal⟩
    · exact (noRepeat (.inl x)).elim
    · exact (noRepeat (.inr y)).elim

end Queen75
