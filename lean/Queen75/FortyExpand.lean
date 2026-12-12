import Queen75.FortyBatch
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem expand_batches : batches.flatMap expand = initial := by decide +kernel

end Queen75.Forty
