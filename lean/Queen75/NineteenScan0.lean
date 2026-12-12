import Queen75.NineteenFilter

/-! Checking the radius constraints for one block of the square table. -/
namespace Queen75.Nineteen
open Queen75.Radii

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
set_option Elab.async false
theorem scanned0 : ((table.drop 0).take 4).all scan = true := by decide +kernel
theorem scanned1 : ((table.drop 4).take 4).all scan = true := by decide +kernel
theorem scanned2 : ((table.drop 8).take 4).all scan = true := by decide +kernel
theorem scanned3 : ((table.drop 12).take 4).all scan = true := by decide +kernel
theorem scanned4 : ((table.drop 16).take 4).all scan = true := by decide +kernel
theorem scanned5 : ((table.drop 20).take 4).all scan = true := by decide +kernel
theorem scanned6 : ((table.drop 24).take 4).all scan = true := by decide +kernel
theorem scanned7 : ((table.drop 28).take 4).all scan = true := by decide +kernel
theorem scanned8 : ((table.drop 32).take 4).all scan = true := by decide +kernel
theorem scanned9 : ((table.drop 36).take 4).all scan = true := by decide +kernel
theorem scanned10 : ((table.drop 40).take 4).all scan = true := by decide +kernel

end Queen75.Nineteen
