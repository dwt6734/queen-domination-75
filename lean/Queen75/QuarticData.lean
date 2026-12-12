import Queen75.Even
namespace Queen75.Full
open Queen75.Even
structure QuarticData (q z w v t : Int) (r : List Int) : Prop where
  hq : 0 ≤ q ∧ q ≤ 500000
  hz : z = 19 ∨ z = -19 ∨ z = 57 ∨ z = -57
  hw : -73 ≤ w ∧ w ≤ 73
  odd : w%2 = 1
  nw : w%19 ≠ 0
  mod19 : (4*q+w*w)%19 = 0
  mod5 : q%5 = 0
  hv : -18 ≤ v ∧ v ≤ 18
  vw : (v-w)%38 = 0 ∨ (v+w)%38 = 0
  ht : -1 ≤ t ∧ t ≤ 1
  lr : r.length = 3
  sr : r.sum = 78*t
  nr : 0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300
  acc : 6*q + 7230*w*w + 6870*z*z = 380*(70300+sq r-78*t*t)+1500*v*v

end Queen75.Full
