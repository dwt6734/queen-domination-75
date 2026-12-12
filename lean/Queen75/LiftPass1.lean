import Queen75.LiftTest
namespace Queen75.Lift

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem checkedPair1 : ((catalog.drop 1).take 1).all auditPair = true := by decide +kernel
theorem checkedPair4 : ((catalog.drop 4).take 1).all auditPair = true := by decide +kernel
theorem checkedPair7 : ((catalog.drop 7).take 1).all auditPair = true := by decide +kernel
theorem checkedPair10 : ((catalog.drop 10).take 1).all auditPair = true := by decide +kernel

end Queen75.Lift
