import Queen75.ThirdRegSound
import Queen75.ThirdRegData21
import Queen75.ThirdRegData23
import Queen75.ThirdRegData25
import Queen75.ThirdRegData27
import Queen75.ThirdRegData29
import Queen75.ThirdRegData31
import Queen75.ThirdRegData33
import Queen75.ThirdRegData35
import Queen75.ThirdRegData37

/-! Exclusion of every regular rectangle, with both vacancy counts. -/
namespace Queen75.Third

theorem Regular.reject {qs : List Cell} {i j : Nat} {a z r d s : Int}
    (w : Regular qs i j a z r d s) : False := by
  apply w.by_checks
  simp only [List.forall_mem_cons]
  exact ⟨Reg.checked21,Reg.checked23,Reg.checked25,Reg.checked27,Reg.checked29,
    Reg.checked31,Reg.checked33,Reg.checked35,Reg.checked37,by simp⟩

end Queen75.Third
