import Queen75.FortyBatch

/-! Kernel calculations for one part of the terminal list. -/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
set_option Elab.async false
theorem pass3 : ((batches.drop 3).take 1).all screen = true := by decide +kernel
theorem pass7 : ((batches.drop 7).take 1).all screen = true := by decide +kernel
theorem pass11 : ((batches.drop 11).take 1).all screen = true := by decide +kernel
theorem pass15 : ((batches.drop 15).take 1).all screen = true := by decide +kernel
theorem pass19 : ((batches.drop 19).take 1).all screen = true := by decide +kernel
theorem pass23 : ((batches.drop 23).take 1).all screen = true := by decide +kernel
theorem pass27 : ((batches.drop 27).take 1).all screen = true := by decide +kernel
theorem pass31 : ((batches.drop 31).take 1).all screen = true := by decide +kernel
theorem pass35 : ((batches.drop 35).take 1).all screen = true := by decide +kernel
theorem pass39 : ((batches.drop 39).take 1).all screen = true := by decide +kernel
theorem pass43 : ((batches.drop 43).take 1).all screen = true := by decide +kernel
theorem pass47 : ((batches.drop 47).take 1).all screen = true := by decide +kernel
theorem pass51 : ((batches.drop 51).take 1).all screen = true := by decide +kernel
theorem pass55 : ((batches.drop 55).take 1).all screen = true := by decide +kernel
theorem pass59 : ((batches.drop 59).take 1).all screen = true := by decide +kernel
theorem pass63 : ((batches.drop 63).take 1).all screen = true := by decide +kernel
theorem pass67 : ((batches.drop 67).take 1).all screen = true := by decide +kernel
theorem pass71 : ((batches.drop 71).take 1).all screen = true := by decide +kernel
theorem pass75 : ((batches.drop 75).take 1).all screen = true := by decide +kernel
theorem pass79 : ((batches.drop 79).take 1).all screen = true := by decide +kernel
theorem pass83 : ((batches.drop 83).take 1).all screen = true := by decide +kernel
theorem pass87 : ((batches.drop 87).take 1).all screen = true := by decide +kernel
theorem pass91 : ((batches.drop 91).take 1).all screen = true := by decide +kernel
theorem pass95 : ((batches.drop 95).take 1).all screen = true := by decide +kernel

end Queen75.Forty
