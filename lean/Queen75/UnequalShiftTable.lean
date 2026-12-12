import Queen75.UnequalShiftCheck
namespace Queen75.Unequal.Shift
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
set_option Elab.async false
private theorem ok2 : tests 2 = true := by decide +kernel
private theorem ok3 : tests 3 = true := by decide +kernel
private theorem ok4 : tests 4 = true := by decide +kernel
private theorem ok5 : tests 5 = true := by decide +kernel
private theorem ok6 : tests 6 = true := by decide +kernel
private theorem ok7 : tests 7 = true := by decide +kernel
private theorem ok8 : tests 8 = true := by decide +kernel

theorem certified (f t : Bool) {e k c : Int} (s : e=1 ∨ e= -1)
    (kl : 2 ≤ k) (ku : k ≤ 8) (ec : c=k+1 ∨ c= -k-10) : test f t e k c = true := by
  have a : tests k = true := by
    rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
  unfold tests at a
  have hf := List.all_eq_true.mp a f (by cases f <;> decide)
  have ht := List.all_eq_true.mp hf t (by cases t <;> decide)
  have he := List.all_eq_true.mp ht e (by simp; omega)
  exact List.all_eq_true.mp he c (by simp; omega)

end Queen75.Unequal.Shift
