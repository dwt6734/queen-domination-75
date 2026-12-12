import Queen75.NineteenFilter

/-! Checking the radius constraints for one block of the square table. -/
namespace Queen75.Nineteen
open Queen75.Radii

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
set_option Elab.async false
theorem scanned11 : ((table.drop 44).take 4).all scan = true := by decide +kernel
theorem scanned12 : ((table.drop 48).take 4).all scan = true := by decide +kernel
theorem scanned13 : ((table.drop 52).take 4).all scan = true := by decide +kernel
theorem scanned14 : ((table.drop 56).take 4).all scan = true := by decide +kernel
theorem scanned15 : ((table.drop 60).take 4).all scan = true := by decide +kernel
theorem scanned16 : ((table.drop 64).take 4).all scan = true := by decide +kernel
theorem scanned17 : ((table.drop 68).take 4).all scan = true := by decide +kernel
theorem scanned18 : ((table.drop 72).take 4).all scan = true := by decide +kernel
theorem scanned19 : ((table.drop 76).take 4).all scan = true := by decide +kernel
theorem scanned20 : ((table.drop 80).take 4).all scan = true := by decide +kernel
theorem scanned21 : ((table.drop 84).take 4).all scan = true := by decide +kernel

end Queen75.Nineteen
