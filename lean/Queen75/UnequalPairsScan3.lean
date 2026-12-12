import Queen75.UnequalPairsCheck

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf19 : piece [28, 32, 34] = true := by decide +kernel
theorem leaf25 : piece [32, 34, 36] = true := by decide +kernel
theorem leaf13 : piece [32, 34] = true := by decide +kernel
theorem leaf29 : piece [28, 32, 34, 36] = true := by decide +kernel
theorem leaf5 : piece [36] = true := by decide +kernel

end Queen75.Unequal
