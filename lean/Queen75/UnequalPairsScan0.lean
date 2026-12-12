import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf16 : piece [28, 30, 32] = true := by decide +kernel
theorem leaf22 : piece [30, 32, 34] = true := by decide +kernel
theorem leaf10 : piece [30, 32] = true := by decide +kernel
theorem leaf26 : piece [28, 30, 32, 34] = true := by decide +kernel
theorem leaf2 : piece [30] = true := by decide +kernel
theorem leaf0 : piece [] = true := by decide +kernel

end Queen75.Unequal
