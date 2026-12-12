import Queen75.ThirdMScan0
import Queen75.ThirdMScan1
import Queen75.ThirdMScan2
import Queen75.ThirdMScan3
import Queen75.ThirdMScan4
import Queen75.ThirdMScan5

namespace Queen75.Third.M108
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
set_option Elab.async false


private def done (l acc : List Int) := walk (l ++ (domain.take 14).reverse) (10-acc.length) acc = true

private theorem stop (acc : List Int) (h : piece acc = true) : done [] acc := h

private theorem combine (a : Int) (l acc : List Int)
    (left : done l (a::acc)) (right : done l acc) (sz : acc.length < 10) :
    done (a::l) acc := by
  unfold done at *
  rw [List.length_cons] at left
  rw [List.cons_append,show 10-acc.length = (10-(acc.length+1))+1 by omega,walk]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨left,by rw [← show 10-acc.length = (10-(acc.length+1))+1 by omega]; exact right⟩

private theorem finish (h : done [37,33,29,25,21] []) : walk domain.reverse 10 [] = true := by
  unfold done at h
  rw [show domain.reverse = [37,33,29,25,21] ++ (domain.take 14).reverse by decide]
  exact h

theorem walk_ok : walk domain.reverse 10 [] = true := by
  exact finish (combine 37 [33, 29, 25, 21] []
    (combine 33 [29, 25, 21] [37]
    (combine 29 [25, 21] [33, 37]
    (combine 25 [21] [29, 33, 37]
    (combine 21 [] [25, 29, 33, 37]
    (stop [21, 25, 29, 33, 37] leaf31) (stop [25, 29, 33, 37] leaf30) (by decide)) (combine 21 [] [29, 33, 37]
    (stop [21, 29, 33, 37] leaf29) (stop [29, 33, 37] leaf25) (by decide)) (by decide)) (combine 25 [21] [33, 37]
    (combine 21 [] [25, 33, 37]
    (stop [21, 25, 33, 37] leaf28) (stop [25, 33, 37] leaf24) (by decide)) (combine 21 [] [33, 37]
    (stop [21, 33, 37] leaf21) (stop [33, 37] leaf15) (by decide)) (by decide)) (by decide)) (combine 29 [25, 21] [37]
    (combine 25 [21] [29, 37]
    (combine 21 [] [25, 29, 37]
    (stop [21, 25, 29, 37] leaf27) (stop [25, 29, 37] leaf23) (by decide)) (combine 21 [] [29, 37]
    (stop [21, 29, 37] leaf20) (stop [29, 37] leaf14) (by decide)) (by decide)) (combine 25 [21] [37]
    (combine 21 [] [25, 37]
    (stop [21, 25, 37] leaf18) (stop [25, 37] leaf12) (by decide)) (combine 21 [] [37]
    (stop [21, 37] leaf9) (stop [37] leaf5) (by decide)) (by decide)) (by decide)) (by decide)) (combine 33 [29, 25, 21] []
    (combine 29 [25, 21] [33]
    (combine 25 [21] [29, 33]
    (combine 21 [] [25, 29, 33]
    (stop [21, 25, 29, 33] leaf26) (stop [25, 29, 33] leaf22) (by decide)) (combine 21 [] [29, 33]
    (stop [21, 29, 33] leaf19) (stop [29, 33] leaf13) (by decide)) (by decide)) (combine 25 [21] [33]
    (combine 21 [] [25, 33]
    (stop [21, 25, 33] leaf17) (stop [25, 33] leaf11) (by decide)) (combine 21 [] [33]
    (stop [21, 33] leaf8) (stop [33] leaf4) (by decide)) (by decide)) (by decide)) (combine 29 [25, 21] []
    (combine 25 [21] [29]
    (combine 21 [] [25, 29]
    (stop [21, 25, 29] leaf16) (stop [25, 29] leaf10) (by decide)) (combine 21 [] [29]
    (stop [21, 29] leaf7) (stop [29] leaf3) (by decide)) (by decide)) (combine 25 [21] []
    (combine 21 [] [25]
    (stop [21, 25] leaf6) (stop [25] leaf2) (by decide)) (combine 21 [] []
    (stop [21] leaf1) (stop [] leaf0) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
end Queen75.Third.M108
