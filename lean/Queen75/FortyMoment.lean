import Queen75.FortyConfiguration
import Queen75.HighCoeff
import Queen75.IntRing

/-!
# Equation (10) on the 40 by 37 grid

Multiplication by x leaves two degrees to account for. The quantity
P(L)-P(Y) is a formal extra row coordinate. It need not belong to the
board and no coverage hypothesis is imposed on it.
-/
namespace Queen75.Forty
open Queen75.ZI
open Queen75.Even (sq)

set_option maxHeartbeats 1500000 in
theorem rectangle_moment {xs ys ls : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 40) (ly : ys.length = 37) (ll : ls.length = 38)
    (sx : xs.sum = 0) :
    703 * sq xs = 740 * (sq ys + (ls.sum - ys.sum)^2) + 20 * sq ls - 20 * ls.sum^2 := by
  have e := W_zero (k := 38) (r := 2) nx ny cov (by omega) (by omega) (by decide)
    ll (by decide) 1 0 (by omega) (by omega)
  simp only [W,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,(show ((0:Nat):Int)=0 by rfl),
    (show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),
    Int.add_zero,Int.zero_add] at e
  simp only [k36_38_38,k37_37_38,k37_38_38,k37_38_39,k38_36_38,k38_37_38,
    k38_37_39,k38_38_38,k38_38_39,k38_38_40,E_mul0,E_mul1,E_mul2,H_mul0,H_mul1,H_mul2,
    sx,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at e
  apply Int.sub_eq_zero.mp
  apply Int.eq_of_mul_eq_mul_left (show (7923452866560:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← e]
  int_ring

private theorem join_nd {xs ys : List Int} {p : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (px : ∀ x ∈ xs, x%2 = p)
    (py : ∀ y ∈ ys, y%2 = 1-p) : (xs ++ ys).Nodup := by
  rw [List.Nodup,List.pairwise_append]
  refine ⟨nx,ny,?_⟩
  intro x hx y hy e
  have := px x hx
  have := py y hy
  omega

variable {Z W R T H J : List Int} {h q : Int}

private theorem join_cover (zr : Cover Z R H H) (wr : Cover W R J J)
    (zt : Cover Z T J J) (wt : Cover W T H H) :
    Cover (Z ++ W) (R ++ T) (H ++ J) (H ++ J) := by
  intro x hx y hy
  have f : H ⊆ H ++ J := fun _ m => List.mem_append.mpr (.inl m)
  have s : J ⊆ H ++ J := fun _ m => List.mem_append.mpr (.inr m)
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · exact (zr x hx y hy).imp (fun m => f m) (fun m => f m)
  · exact (zt x hx y hy).imp (fun m => s m) (fun m => s m)
  · exact (wr x hx y hy).imp (fun m => s m) (fun m => s m)
  · exact (wt x hx y hy).imp (fun m => f m) (fun m => f m)

theorem Config.cover (c : Config Z W R T H J h q) :
    Cover (Z ++ W) (R ++ T) (H ++ J) (H ++ J) :=
  join_cover c.zr c.wr c.zt c.wt

private theorem joined_moment (nx : (Z ++ W).Nodup) (ny : (R ++ T).Nodup)
    (cov : Cover (Z ++ W) (R ++ T) (H ++ J) (H ++ J))
    (lz : Z.length = 20) (lw : W.length = 20) (lr : R.length = 19)
    (lt : T.length = 18) (lh : H.length = 19) (lj : J.length = 19)
    (sz : Z.sum=0) (sw : W.sum=0) :
    703*(sq Z + sq W) = 740*(sq R + sq T + (H.sum + J.sum - (R.sum + T.sum))^2)
      + 20*(sq H + sq J) - 20*(H.sum + J.sum)^2 := by
  have x := Full.perm_moments (List.Perm.refl (Z ++ W))
  have y := Full.perm_moments (List.Perm.refl (R ++ T))
  have l := Full.perm_moments (List.Perm.refl (H ++ J))
  rw [x.2,y.2,y.1,l.2,l.1]
  exact rectangle_moment nx ny cov (by rw [List.length_append,lz,lw])
    (by rw [List.length_append,lr,lt]) (by rw [List.length_append,lh,lj])
    (by rw [← x.1,sz,sw]; rfl)

theorem Config.moment (c : Config Z W R T H J h q) :
    703*(sq Z + sq W) = 740*(sq R + sq T + (H.sum + J.sum - (R.sum + T.sum))^2)
      + 20*(sq H + sq J) - 20*(H.sum + J.sum)^2 :=
  joined_moment (join_nd c.nz c.nw c.pz c.pw) (join_nd c.nr c.nt c.pr c.pt)
    c.cover c.lz c.lw c.lr c.lt c.lh c.lj c.sumZ c.sumW

theorem Grid.moment (g : Grid Z W R T H J) :
    703*(sq Z + sq W) = 740*(sq R + sq T) + 20*(sq H + sq J) +
      2940*((H.sum + J.sum)*(H.sum + J.sum)) := by
  have e := joined_moment (join_nd g.nz g.nw g.pz g.pw) (join_nd g.nr g.nt g.pr g.pt)
    (join_cover g.zr g.wr g.zt g.wt) g.lz g.lw g.lr g.lt g.lh g.lj g.sumZ g.sumW
  have s : R.sum + T.sum = -(H.sum + J.sum) := by have := g.total; omega
  rw [e,s]
  int_ring

end Queen75.Forty
