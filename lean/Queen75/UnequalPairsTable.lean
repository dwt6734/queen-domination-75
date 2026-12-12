import Queen75.UnequalPairsScan0
import Queen75.UnequalPairsScan1
import Queen75.UnequalPairsScan2
import Queen75.UnequalPairsScan3
import Queen75.UnequalPairsScan4
import Queen75.UnequalPairsScan5

namespace Queen75.Unequal
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false


private def done (l acc : List Int) := walk (l ++ (offsets.take 13).reverse) (9-acc.length) acc = true

private theorem stop (acc : List Int) (h : piece acc = true) : done [] acc := h

private theorem combine (a : Int) (l acc : List Int)
    (left : done l (a::acc)) (right : done l acc) (sz : acc.length < 9) :
    done (a::l) acc := by
  unfold done at *
  rw [List.length_cons] at left
  rw [List.cons_append,show 9-acc.length = (9-(acc.length+1))+1 by omega,walk]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨left,by rw [← show 9-acc.length = (9-(acc.length+1))+1 by omega]; exact right⟩

private theorem finish (h : done [36,34,32,30,28] []) : walk offsets.reverse 9 [] = true := by
  unfold done at h
  rw [show offsets.reverse = [36,34,32,30,28] ++ (offsets.take 13).reverse by decide]
  exact h

theorem walk_ok : walk offsets.reverse 9 [] = true := by
  exact finish (combine 36 [34, 32, 30, 28] []
    (combine 34 [32, 30, 28] [36]
    (combine 32 [30, 28] [34, 36]
    (combine 30 [28] [32, 34, 36]
    (combine 28 [] [30, 32, 34, 36]
    (stop [28, 30, 32, 34, 36] leaf31) (stop [30, 32, 34, 36] leaf30) (by decide)) (combine 28 [] [32, 34, 36]
    (stop [28, 32, 34, 36] leaf29) (stop [32, 34, 36] leaf25) (by decide)) (by decide)) (combine 30 [28] [34, 36]
    (combine 28 [] [30, 34, 36]
    (stop [28, 30, 34, 36] leaf28) (stop [30, 34, 36] leaf24) (by decide)) (combine 28 [] [34, 36]
    (stop [28, 34, 36] leaf21) (stop [34, 36] leaf15) (by decide)) (by decide)) (by decide)) (combine 32 [30, 28] [36]
    (combine 30 [28] [32, 36]
    (combine 28 [] [30, 32, 36]
    (stop [28, 30, 32, 36] leaf27) (stop [30, 32, 36] leaf23) (by decide)) (combine 28 [] [32, 36]
    (stop [28, 32, 36] leaf20) (stop [32, 36] leaf14) (by decide)) (by decide)) (combine 30 [28] [36]
    (combine 28 [] [30, 36]
    (stop [28, 30, 36] leaf18) (stop [30, 36] leaf12) (by decide)) (combine 28 [] [36]
    (stop [28, 36] leaf9) (stop [36] leaf5) (by decide)) (by decide)) (by decide)) (by decide)) (combine 34 [32, 30, 28] []
    (combine 32 [30, 28] [34]
    (combine 30 [28] [32, 34]
    (combine 28 [] [30, 32, 34]
    (stop [28, 30, 32, 34] leaf26) (stop [30, 32, 34] leaf22) (by decide)) (combine 28 [] [32, 34]
    (stop [28, 32, 34] leaf19) (stop [32, 34] leaf13) (by decide)) (by decide)) (combine 30 [28] [34]
    (combine 28 [] [30, 34]
    (stop [28, 30, 34] leaf17) (stop [30, 34] leaf11) (by decide)) (combine 28 [] [34]
    (stop [28, 34] leaf8) (stop [34] leaf4) (by decide)) (by decide)) (by decide)) (combine 32 [30, 28] []
    (combine 30 [28] [32]
    (combine 28 [] [30, 32]
    (stop [28, 30, 32] leaf16) (stop [30, 32] leaf10) (by decide)) (combine 28 [] [32]
    (stop [28, 32] leaf7) (stop [32] leaf3) (by decide)) (by decide)) (combine 30 [28] []
    (combine 28 [] [30]
    (stop [28, 30] leaf6) (stop [30] leaf2) (by decide)) (combine 28 [] []
    (stop [28] leaf1) (stop [] leaf0) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
end Queen75.Unequal
