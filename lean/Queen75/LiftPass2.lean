import Queen75.LiftTest
namespace Queen75.Lift

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem checkedPair2 : ((catalog.drop 2).take 1).all auditPair = true := by decide +kernel
theorem checkedPair5 : ((catalog.drop 5).take 1).all auditPair = true := by decide +kernel
theorem checkedPair8 : ((catalog.drop 8).take 1).all auditPair = true := by decide +kernel
theorem checkedPair11 : ((catalog.drop 11).take 1).all auditPair = true := by decide +kernel

end Queen75.Lift
