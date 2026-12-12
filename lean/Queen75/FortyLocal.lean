import Queen75.FortyConfiguration
import Queen75.HighCoeff
import Queen75.IntRing

/-!
# The order-two equation for a 20 by 19 rectangle

The coefficient is taken after multiplying the vanishing polynomial by x.
The common label list may have nonzero mean. Its second moment cancels.
-/
namespace Queen75.Forty
open Queen75.ZI Queen75.Even

set_option maxHeartbeats 1800000

theorem local_moment {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length=20) (ly : ys.length=19) (ll : ls.length=19) (sx : xs.sum=0) :
    19*sq xs - (19*sq ys - ys.sum^2 + 20*(ls.sum-ys.sum)^2) = 0 := by
  have h := W_zero (k := 18) (r := 2) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 1 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),Int.add_zero,Int.zero_add] at h
  simp only [k17_19_18,k18_18_18,k18_19_18,k18_19_19,k19_17_18,k19_18_18,
    k19_18_19,k19_19_18,k19_19_19,k19_19_20,
    E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,sx,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  apply Int.eq_of_mul_eq_mul_left (show (806547456:Int) ≠ 0 by decide)
  rw [Int.mul_zero,← h]
  int_ring

theorem Config.local_eq {Z W R T H J : List Int} {h q : Int} (c : Config Z W R T H J h q) :
    19 * sq W = 19 * sq Z + 20*((J.sum+h)^2-h^2) := by
  have p := local_moment c.nw c.nr c.wr c.lw c.lr c.lj c.sumW
  have s := perm_sum c.lifted
  rw [List.sum_cons,c.sumZ] at s
  have e : sq Z = h*h + sq R := perm_sum (c.lifted.map (fun x => x*x))
  rw [e]
  rw [show R.sum = -h by omega] at p
  calc
    19 * sq W = 19 * sq R - (-h)^2 + 20*(J.sum- -h)^2 := by omega
    _ = _ := by int_ring

end Queen75.Forty
