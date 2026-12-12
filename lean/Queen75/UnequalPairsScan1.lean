import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf17 : piece [28, 30, 34] = true := by decide +kernel
theorem leaf23 : piece [30, 32, 36] = true := by decide +kernel
theorem leaf11 : piece [30, 34] = true := by decide +kernel
theorem leaf27 : piece [28, 30, 32, 36] = true := by decide +kernel
theorem leaf3 : piece [32] = true := by decide +kernel

end Queen75.Unequal
