import Queen75.LiftTest
namespace Queen75.Lift

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem checkedPair0 : ((catalog.drop 0).take 1).all auditPair = true := by decide +kernel
theorem checkedPair3 : ((catalog.drop 3).take 1).all auditPair = true := by decide +kernel
theorem checkedPair6 : ((catalog.drop 6).take 1).all auditPair = true := by decide +kernel
theorem checkedPair9 : ((catalog.drop 9).take 1).all auditPair = true := by decide +kernel

end Queen75.Lift
