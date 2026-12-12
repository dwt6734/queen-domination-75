import Queen75.TwoCases
import Queen75.UnequalTransport
import Queen75.FourthCommon

/-!
# Unconditional reduction at the level of actual placements

The left alternative pins down both progressions and the four extra
diagonal entries. In the right alternative every vacancy set has its
prescribed size and the four integer rectangles use the same centres.
-/
namespace Queen75
open Four Large

def Aligned (qs : List Cell) (i j : Nat) :=
  ∃ p q : Int, p%2=i ∧ q%2=j ∧ Residual qs i j p q

def Front (qs : List Cell) :=
  ∃ i j, SelectedGrid qs i j ∧
    (∀ p q : Int, Spacing.score qs 1 p q ≤ 33) ∧
    (Aligned qs i j ∨ (vc qs j=18 ∧ vr qs i=18 ∧ Unequal.Realized qs i j))

theorem narrow {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (len : qs.length=38) :
    (vc qs 0 ≠ 20 ∧ vc qs 1 ≠ 20 ∧ vr qs 0 ≠ 20 ∧ vr qs 1 ≠ 20) ∧
    vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75 := by
  have h := last_two_cases ok dom len
  simp only [lastTwo,List.mem_cons,List.not_mem_nil,or_false,profile,sizes,
    Prod.swap_prod_mk,Prod.mk.injEq] at h
  omega


theorem front {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (len : qs.length=38) : Front qs := by
  obtain ⟨small,ht⟩ := narrow ok dom len
  have bal := balanced38 ok dom len
  obtain ⟨i,j,sel⟩ := select_final_grid ok dom bal small ht
  have cap := fun p q => (mod_three_one_repeat ok dom bal ht p q).2
  refine ⟨i,j,sel,cap,?_⟩
  obtain ⟨a,b,sp⟩ := selected_mod_four sel
  have := sp.ax
  have := sp.by'
  rcases sp.counts with ⟨_,⟨d,s⟩|⟨d,s⟩⟩|⟨_,lab⟩
  · obtain ⟨p,q,w⟩ := Large.nine sel sp d s
    have := w.parity
    exact .inl ⟨p,q,by omega,by omega,w.residual sel sp (cap p q) ok len⟩
  · obtain ⟨p,q,w⟩ := Large.ten sel sp d s
    have := w.parity
    exact .inl ⟨p,q,by omega,by omega,w.residual sel sp (cap p q) ok len⟩
  · obtain ⟨x,y⟩ := sp.smaller sel lab
    exact .inr ⟨x,y,Unequal.realized sel sp lab⟩

theorem exact_iff_front : IsDominationNumber 75 39 ↔
    ∀ qs : List Cell, Legal 75 qs → qs.length=38 → Front qs → ¬Dominates 75 qs := by
  rw [exact_iff_no38]
  constructor
  · exact fun f qs ok len _ dom => f ⟨qs,ok,len,dom⟩
  · rintro f ⟨qs,ok,len,dom⟩
    exact f qs ok len (front ok dom len) dom

end Queen75
