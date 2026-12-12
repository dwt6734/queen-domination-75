import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf20 : piece [28, 32, 36] = true := by decide +kernel
theorem leaf6 : piece [28, 30] = true := by decide +kernel
theorem leaf8 : piece [28, 34] = true := by decide +kernel
theorem leaf14 : piece [32, 36] = true := by decide +kernel
theorem leaf30 : piece [30, 32, 34, 36] = true := by decide +kernel

end Queen75.Unequal
