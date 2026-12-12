import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf18 : piece [28, 30, 36] = true := by decide +kernel
theorem leaf24 : piece [30, 34, 36] = true := by decide +kernel
theorem leaf12 : piece [30, 36] = true := by decide +kernel
theorem leaf28 : piece [28, 30, 34, 36] = true := by decide +kernel
theorem leaf4 : piece [34] = true := by decide +kernel

end Queen75.Unequal
