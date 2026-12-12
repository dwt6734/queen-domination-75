import Queen75.FortyBatch

/-! Kernel calculations for one part of the terminal list. -/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
set_option Elab.async false
theorem pass2 : ((batches.drop 2).take 1).all screen = true := by decide +kernel
theorem pass6 : ((batches.drop 6).take 1).all screen = true := by decide +kernel
theorem pass10 : ((batches.drop 10).take 1).all screen = true := by decide +kernel
theorem pass14 : ((batches.drop 14).take 1).all screen = true := by decide +kernel
theorem pass18 : ((batches.drop 18).take 1).all screen = true := by decide +kernel
theorem pass22 : ((batches.drop 22).take 1).all screen = true := by decide +kernel
theorem pass26 : ((batches.drop 26).take 1).all screen = true := by decide +kernel
theorem pass30 : ((batches.drop 30).take 1).all screen = true := by decide +kernel
theorem pass34 : ((batches.drop 34).take 1).all screen = true := by decide +kernel
theorem pass38 : ((batches.drop 38).take 1).all screen = true := by decide +kernel
theorem pass42 : ((batches.drop 42).take 1).all screen = true := by decide +kernel
theorem pass46 : ((batches.drop 46).take 1).all screen = true := by decide +kernel
theorem pass50 : ((batches.drop 50).take 1).all screen = true := by decide +kernel
theorem pass54 : ((batches.drop 54).take 1).all screen = true := by decide +kernel
theorem pass58 : ((batches.drop 58).take 1).all screen = true := by decide +kernel
theorem pass62 : ((batches.drop 62).take 1).all screen = true := by decide +kernel
theorem pass66 : ((batches.drop 66).take 1).all screen = true := by decide +kernel
theorem pass70 : ((batches.drop 70).take 1).all screen = true := by decide +kernel
theorem pass74 : ((batches.drop 74).take 1).all screen = true := by decide +kernel
theorem pass78 : ((batches.drop 78).take 1).all screen = true := by decide +kernel
theorem pass82 : ((batches.drop 82).take 1).all screen = true := by decide +kernel
theorem pass86 : ((batches.drop 86).take 1).all screen = true := by decide +kernel
theorem pass90 : ((batches.drop 90).take 1).all screen = true := by decide +kernel
theorem pass94 : ((batches.drop 94).take 1).all screen = true := by decide +kernel

end Queen75.Forty
