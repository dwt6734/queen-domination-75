import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf21 : piece [21, 33, 37] = true := by decide +kernel
theorem leaf7 : piece [21, 29] = true := by decide +kernel
theorem leaf9 : piece [21, 37] = true := by decide +kernel
theorem leaf15 : piece [33, 37] = true := by decide +kernel
theorem leaf1 : piece [21] = true := by decide +kernel
theorem leaf31 : piece [21, 25, 29, 33, 37] = true := by decide +kernel

end Queen75.Third.M108
