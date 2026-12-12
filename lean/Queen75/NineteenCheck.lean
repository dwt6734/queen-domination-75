import Queen75.NineteenTrees

/-! Kernel checks for the terminal certificates. -/
namespace Queen75.Nineteen
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem ok0 : ((bundle.drop 0).take 3).all verify = true := by decide +kernel
private theorem ok1 : ((bundle.drop 3).take 3).all verify = true := by decide +kernel
private theorem ok2 : ((bundle.drop 6).take 3).all verify = true := by decide +kernel
private theorem ok3 : ((bundle.drop 9).take 3).all verify = true := by decide +kernel
private theorem ok4 : ((bundle.drop 12).take 3).all verify = true := by decide +kernel
private theorem ok5 : ((bundle.drop 15).take 3).all verify = true := by decide +kernel
private theorem ok6 : ((bundle.drop 18).take 3).all verify = true := by decide +kernel
private theorem ok7 : ((bundle.drop 21).take 3).all verify = true := by decide +kernel
private theorem ok8 : ((bundle.drop 24).take 3).all verify = true := by decide +kernel
private theorem ok9 : ((bundle.drop 27).take 3).all verify = true := by decide +kernel
private theorem ok10 : ((bundle.drop 30).take 3).all verify = true := by decide +kernel
private theorem ok11 : ((bundle.drop 33).take 3).all verify = true := by decide +kernel
private theorem ok12 : ((bundle.drop 36).take 3).all verify = true := by decide +kernel
private theorem ok13 : ((bundle.drop 39).take 3).all verify = true := by decide +kernel
private theorem ok14 : ((bundle.drop 42).take 3).all verify = true := by decide +kernel
private theorem ok15 : ((bundle.drop 45).take 3).all verify = true := by decide +kernel
private theorem ok16 : ((bundle.drop 48).take 3).all verify = true := by decide +kernel
private theorem ok17 : ((bundle.drop 51).take 3).all verify = true := by decide +kernel
private theorem ok18 : ((bundle.drop 54).take 3).all verify = true := by decide +kernel
private theorem ok19 : ((bundle.drop 57).take 3).all verify = true := by decide +kernel
private theorem ok20 : ((bundle.drop 60).take 3).all verify = true := by decide +kernel
private theorem ok21 : ((bundle.drop 63).take 3).all verify = true := by decide +kernel
private theorem ok22 : ((bundle.drop 66).take 3).all verify = true := by decide +kernel
private theorem ok23 : ((bundle.drop 69).take 3).all verify = true := by decide +kernel

theorem certified : bundle.all verify = true := by
  have split : bundle =
    ((bundle.drop 0).take 3) ++
    ((bundle.drop 3).take 3) ++
    ((bundle.drop 6).take 3) ++
    ((bundle.drop 9).take 3) ++
    ((bundle.drop 12).take 3) ++
    ((bundle.drop 15).take 3) ++
    ((bundle.drop 18).take 3) ++
    ((bundle.drop 21).take 3) ++
    ((bundle.drop 24).take 3) ++
    ((bundle.drop 27).take 3) ++
    ((bundle.drop 30).take 3) ++
    ((bundle.drop 33).take 3) ++
    ((bundle.drop 36).take 3) ++
    ((bundle.drop 39).take 3) ++
    ((bundle.drop 42).take 3) ++
    ((bundle.drop 45).take 3) ++
    ((bundle.drop 48).take 3) ++
    ((bundle.drop 51).take 3) ++
    ((bundle.drop 54).take 3) ++
    ((bundle.drop 57).take 3) ++
    ((bundle.drop 60).take 3) ++
    ((bundle.drop 63).take 3) ++
    ((bundle.drop 66).take 3) ++
    ((bundle.drop 69).take 3) := by rfl
  conv => lhs; arg 1; rw [split]
  simp only [List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, Bool.and_true]

end Queen75.Nineteen
