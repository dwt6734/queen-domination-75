import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf16 : piece [21, 25, 29] = true := by decide +kernel
theorem leaf22 : piece [25, 29, 33] = true := by decide +kernel
theorem leaf10 : piece [25, 29] = true := by decide +kernel
theorem leaf26 : piece [21, 25, 29, 33] = true := by decide +kernel
theorem leaf2 : piece [25] = true := by decide +kernel
theorem leaf0 : piece [] = true := by decide +kernel

end Queen75.Third.M108
