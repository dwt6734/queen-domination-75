import Queen75.FortyBatch

/-! Kernel calculations for one part of the terminal list. -/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
set_option Elab.async false
theorem pass1 : ((batches.drop 1).take 1).all screen = true := by decide +kernel
theorem pass5 : ((batches.drop 5).take 1).all screen = true := by decide +kernel
theorem pass9 : ((batches.drop 9).take 1).all screen = true := by decide +kernel
theorem pass13 : ((batches.drop 13).take 1).all screen = true := by decide +kernel
theorem pass17 : ((batches.drop 17).take 1).all screen = true := by decide +kernel
theorem pass21 : ((batches.drop 21).take 1).all screen = true := by decide +kernel
theorem pass25 : ((batches.drop 25).take 1).all screen = true := by decide +kernel
theorem pass29 : ((batches.drop 29).take 1).all screen = true := by decide +kernel
theorem pass33 : ((batches.drop 33).take 1).all screen = true := by decide +kernel
theorem pass37 : ((batches.drop 37).take 1).all screen = true := by decide +kernel
theorem pass41 : ((batches.drop 41).take 1).all screen = true := by decide +kernel
theorem pass45 : ((batches.drop 45).take 1).all screen = true := by decide +kernel
theorem pass49 : ((batches.drop 49).take 1).all screen = true := by decide +kernel
theorem pass53 : ((batches.drop 53).take 1).all screen = true := by decide +kernel
theorem pass57 : ((batches.drop 57).take 1).all screen = true := by decide +kernel
theorem pass61 : ((batches.drop 61).take 1).all screen = true := by decide +kernel
theorem pass65 : ((batches.drop 65).take 1).all screen = true := by decide +kernel
theorem pass69 : ((batches.drop 69).take 1).all screen = true := by decide +kernel
theorem pass73 : ((batches.drop 73).take 1).all screen = true := by decide +kernel
theorem pass77 : ((batches.drop 77).take 1).all screen = true := by decide +kernel
theorem pass81 : ((batches.drop 81).take 1).all screen = true := by decide +kernel
theorem pass85 : ((batches.drop 85).take 1).all screen = true := by decide +kernel
theorem pass89 : ((batches.drop 89).take 1).all screen = true := by decide +kernel
theorem pass93 : ((batches.drop 93).take 1).all screen = true := by decide +kernel

end Queen75.Forty
