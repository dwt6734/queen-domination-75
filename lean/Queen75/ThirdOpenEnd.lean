import Queen75.ThirdOpenSound
import Queen75.ThirdOpenData21
import Queen75.ThirdOpenData23
import Queen75.ThirdOpenData25
import Queen75.ThirdOpenData27
import Queen75.ThirdOpenData29
import Queen75.ThirdOpenData31
import Queen75.ThirdOpenData33
import Queen75.ThirdOpenData35
import Queen75.ThirdOpenData37

/-!
# Arbitrary complementary rows in the unit-step branch

The only chain hypothesis is on the columns.  In particular the result
applies with either allowed split of the eighteen complementary rows.
-/
namespace Queen75.Third

theorem Start.reject_chain {qs : List Cell} {i j : Nat} {a A : Int}
    (b : Start qs i j a) (o : OddType qs i j a) (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (px : (X qs i a).Perm (fullChain A 1)) : False := by
  apply OpenBand.reject b o ba px
  simp only [List.forall_mem_cons]
  exact ⟨OpenBand.checked21,OpenBand.checked23,OpenBand.checked25,OpenBand.checked27,
    OpenBand.checked29,OpenBand.checked31,OpenBand.checked33,OpenBand.checked35,
    OpenBand.checked37,by simp⟩

end Queen75.Third
