import Queen75.ThirdMCheck

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem leaf19 : piece [21, 29, 33] = true := by decide +kernel
theorem leaf25 : piece [29, 33, 37] = true := by decide +kernel
theorem leaf13 : piece [29, 33] = true := by decide +kernel
theorem leaf29 : piece [21, 29, 33, 37] = true := by decide +kernel
theorem leaf5 : piece [37] = true := by decide +kernel

end Queen75.Third.M108
