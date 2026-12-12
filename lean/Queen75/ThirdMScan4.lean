import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf20 : piece [21, 29, 37] = true := by decide +kernel
theorem leaf6 : piece [21, 25] = true := by decide +kernel
theorem leaf8 : piece [21, 33] = true := by decide +kernel
theorem leaf14 : piece [29, 37] = true := by decide +kernel
theorem leaf30 : piece [25, 29, 33, 37] = true := by decide +kernel

end Queen75.Third.M108
