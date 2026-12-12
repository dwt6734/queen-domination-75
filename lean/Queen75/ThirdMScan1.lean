import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf17 : piece [21, 25, 33] = true := by decide +kernel
theorem leaf23 : piece [25, 29, 37] = true := by decide +kernel
theorem leaf11 : piece [25, 33] = true := by decide +kernel
theorem leaf27 : piece [21, 25, 29, 37] = true := by decide +kernel
theorem leaf3 : piece [29] = true := by decide +kernel

end Queen75.Third.M108
