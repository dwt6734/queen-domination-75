import Queen75.FortyBatch

/-! Kernel calculations for one part of the terminal list. -/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
set_option Elab.async false
theorem pass0 : ((batches.drop 0).take 1).all screen = true := by decide +kernel
theorem pass4 : ((batches.drop 4).take 1).all screen = true := by decide +kernel
theorem pass8 : ((batches.drop 8).take 1).all screen = true := by decide +kernel
theorem pass12 : ((batches.drop 12).take 1).all screen = true := by decide +kernel
theorem pass16 : ((batches.drop 16).take 1).all screen = true := by decide +kernel
theorem pass20 : ((batches.drop 20).take 1).all screen = true := by decide +kernel
theorem pass24 : ((batches.drop 24).take 1).all screen = true := by decide +kernel
theorem pass28 : ((batches.drop 28).take 1).all screen = true := by decide +kernel
theorem pass32 : ((batches.drop 32).take 1).all screen = true := by decide +kernel
theorem pass36 : ((batches.drop 36).take 1).all screen = true := by decide +kernel
theorem pass40 : ((batches.drop 40).take 1).all screen = true := by decide +kernel
theorem pass44 : ((batches.drop 44).take 1).all screen = true := by decide +kernel
theorem pass48 : ((batches.drop 48).take 1).all screen = true := by decide +kernel
theorem pass52 : ((batches.drop 52).take 1).all screen = true := by decide +kernel
theorem pass56 : ((batches.drop 56).take 1).all screen = true := by decide +kernel
theorem pass60 : ((batches.drop 60).take 1).all screen = true := by decide +kernel
theorem pass64 : ((batches.drop 64).take 1).all screen = true := by decide +kernel
theorem pass68 : ((batches.drop 68).take 1).all screen = true := by decide +kernel
theorem pass72 : ((batches.drop 72).take 1).all screen = true := by decide +kernel
theorem pass76 : ((batches.drop 76).take 1).all screen = true := by decide +kernel
theorem pass80 : ((batches.drop 80).take 1).all screen = true := by decide +kernel
theorem pass84 : ((batches.drop 84).take 1).all screen = true := by decide +kernel
theorem pass88 : ((batches.drop 88).take 1).all screen = true := by decide +kernel
theorem pass92 : ((batches.drop 92).take 1).all screen = true := by decide +kernel

end Queen75.Forty
