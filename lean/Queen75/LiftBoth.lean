import Queen75.LiftPass0
import Queen75.LiftPass1
import Queen75.LiftPass2
import Queen75.LiftCases
import Queen75.LiftSound
import Queen75.ColourBalance

/-!
# A 19+19 split rules out twenty vacancies on the other axis

The proof uses the two one-row deletions simultaneously. Neither
the number of repetitions nor the total number of vacancies on the
opposite axis is an assumption.
-/
namespace Queen75
namespace Lift

private theorem next_part (i : Nat) (a : ((catalog.drop i).take 1).all auditPair = true)
    (b : (catalog.drop (i+1)).all auditPair = true) :
    (catalog.drop i).all auditPair = true := by
  have h := congrArg (fun l => l.all auditPair) (List.take_append_drop 1 (catalog.drop i))
  simp only [List.all_append,List.drop_drop,a,b,Bool.and_self] at h
  exact h.symm

theorem complete_test : catalog.all auditPair = true := by
  suffices h : (catalog.drop 0).all auditPair = true by simpa only [List.drop_zero] using h
  apply next_part 0 checkedPair0
  apply next_part 1 checkedPair1
  apply next_part 2 checkedPair2
  apply next_part 3 checkedPair3
  apply next_part 4 checkedPair4
  apply next_part 5 checkedPair5
  apply next_part 6 checkedPair6
  apply next_part 7 checkedPair7
  apply next_part 8 checkedPair8
  apply next_part 9 checkedPair9
  apply next_part 10 checkedPair10
  apply next_part 11 checkedPair11
  rw [List.drop_eq_nil_of_le (show catalog.length ≤ 12 by decide +kernel)]
  rfl

theorem Grid.impossible {Z W Y R H J : List Int} (g : Grid Z W Y R H J) : False := by
  obtain ⟨zs,h,k,hs,js,d,t⟩ := g.duo
  obtain ⟨ps,a,b,m,x,y,u,v⟩ := both_parts t.first t.second
  exact t.reject x y u v (List.all_eq_true.mp complete_test _ m)

end Lift

theorem no_twenty_by_nineteens {qs : List Cell}
    (ok : Legal 75 qs) (dom : Dominates 75 qs) (hk : qs.length=38)
    (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (tw : vc qs 0=20 ∨ vc qs 1=20) : False := by
  have b := balanced38 ok dom hk
  obtain ⟨_,_,_,_,_,_,g⟩ := (Lift.fixed_board ok dom hk b r0 r1 tw).grid
  exact g.impossible

end Queen75
