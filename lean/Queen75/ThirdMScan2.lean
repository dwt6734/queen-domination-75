import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf18 : piece [21, 25, 37] = true := by decide +kernel
theorem leaf24 : piece [25, 33, 37] = true := by decide +kernel
theorem leaf12 : piece [25, 37] = true := by decide +kernel
theorem leaf28 : piece [21, 25, 33, 37] = true := by decide +kernel
theorem leaf4 : piece [33] = true := by decide +kernel

end Queen75.Third.M108
