import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf21 : piece [28, 34, 36] = true := by decide +kernel
theorem leaf7 : piece [28, 32] = true := by decide +kernel
theorem leaf9 : piece [28, 36] = true := by decide +kernel
theorem leaf15 : piece [34, 36] = true := by decide +kernel
theorem leaf1 : piece [28] = true := by decide +kernel
theorem leaf31 : piece [28, 30, 32, 34, 36] = true := by decide +kernel

end Queen75.Unequal
