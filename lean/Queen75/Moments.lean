import Queen75.Leading
import Queen75.Cancellation
import Queen75.Profile

/-! Part I.1. Sharp grids have two even sides. Grids with at most
one unit of perimeter slack satisfy the first and mixed second
moment identities. All grid and queen coordinates are unshifted. -/
namespace Queen75
namespace Interp
private theorem nonzero {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (px : 0 < xs.length) (py : 0 < ys.length) :
    wt xs * wt ys ≠ 0 :=
  fun e => (Int.mul_eq_zero.mp e).elim (wt_ne nx px) (wt_ne ny py)

theorem even_tight : EvenTight := by
  intro xs ys qs nx ny cov px py eq
  by_cases e : xs.length%2 = 0
  · omega
  have t := T_top xs ys qs 0 0 ((xs.length:Int)-1) (by omega) (by omega)
  rw [T_zero cov] at t
  have k := (Int.mul_eq_zero.mp t.symm).resolve_left (nonzero nx ny px py)
  exact False.elim (K_ne qs.length _ (by omega) (by omega) (by omega) k)

private theorem moment1 {xs ys : List Nat} {qs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : GridCovered xs ys qs)
    (ax : 2 ≤ xs.length) (ay : 2 ≤ ys.length)
    (h : 2*qs.length + 1 ≤ xs.length + ys.length) (par : xs.length%2 = 0) :
    Xs xs * K qs.length xs.length - 2 * dx qs ((xs.length:Int)-2) = 0 := by
  let j := xs.length + ys.length - (2*qs.length+1)
  have t := T_one_x xs ys qs 0 j ((xs.length:Int)-1) (by unfold j; omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [T_zero cov, show (xs.length:Int)-1+1 = xs.length by omega,
    show (xs.length:Int)-1-1 = (xs.length:Int)-2 by omega] at t
  exact (Int.mul_eq_zero.mp t.symm).resolve_left (nonzero nx ny (by omega) (by omega))

theorem mean_even {xs ys : List Nat} {qs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : GridCovered xs ys qs)
    (ax : 2 ≤ xs.length) (ay : 2 ≤ ys.length)
    (h : 2*qs.length + 1 ≤ xs.length + ys.length) (par : xs.length%2 = 0) :
    (qs.length:Int) * Xs xs = (xs.length:Int) * U qs := by
  have bound := grid_bound nx ny ax ay cov
  exact cancel_mean _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (moment1 nx ny cov ax ay h par)

private theorem cov_even {xs ys : List Nat} {qs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : GridCovered xs ys qs)
    (ax : 2 ≤ xs.length) (ay : 2 ≤ ys.length)
    (h : 2*qs.length + 1 ≤ xs.length + ys.length) (par : xs.length%2 = 0)
    (sz : xs.length+2 ≤ 2*qs.length) :
    (qs.length:Int) * W qs = U qs * V qs := by
  let j := xs.length + ys.length - 2*qs.length
  have t := T_two xs ys qs 0 j ((xs.length:Int)-1) (by unfold j; omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [T_zero cov, show (xs.length:Int)-1+1 = xs.length by omega,
    show (xs.length:Int)-1-1 = (xs.length:Int)-2 by omega] at t
  exact cancel_cov _ xs.length (Xs xs) (Xs ys) _ _ _ (by omega) (by omega)
    (by omega) (by omega) (moment1 nx ny cov ax ay h par)
    ((Int.mul_eq_zero.mp t.symm).resolve_left (nonzero nx ny (by omega) (by omega)))

theorem swap_grid {xs ys : List Nat} {qs : List Cell} (h : GridCovered xs ys qs) :
    GridCovered ys xs (qs.map Prod.swap) := by
  intro y hy x hx
  obtain ⟨q,hq,hd⟩ := h x hx y hy
  refine ⟨q.swap,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
  simp only [Prod.fst_swap,Prod.snd_swap]
  omega

/-- In the original coordinates, the cross moment of the intersections
is the product of the means times their number. -/
theorem covariance {xs ys : List Nat} {qs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : GridCovered xs ys qs)
    (ax : 2 ≤ xs.length) (ay : 2 ≤ ys.length)
    (h : 2*qs.length + 1 ≤ xs.length + ys.length) :
    (qs.length:Int) * W qs = U qs * V qs := by
  have bound := grid_bound nx ny ax ay cov
  by_cases small : qs.length < 2
  · rcases qs with _|⟨q,_|⟨p,t⟩⟩ <;> simp [U,V,W] at * <;> omega
  have opt : (xs.length % 2 = 0 ∧ xs.length+2 ≤ 2*qs.length) ∨
      (ys.length % 2 = 0 ∧ ys.length+2 ≤ 2*qs.length) := by
    by_cases eq : xs.length + ys.length = 2*qs.length+2
    · have := even_tight nx ny cov (by omega) (by omega) eq
      omega
    · omega
  rcases opt with ⟨ev,s⟩ | ⟨ev,s⟩
  · exact cov_even nx ny cov ax ay h ev s
  · have t := cov_even ny nx (swap_grid cov) ay ax (by rw [List.length_map];omega) ev
        (by rw [List.length_map];omega)
    simpa [U,V,W,Function.comp_def,Int.mul_comm] using t

theorem cov18 : Cov18 := by
  intro xs ys qs nx ny cov n ax ay s p q
  have t := covariance nx ny cov ax ay (by omega)
  change U qs % 2 = 1 at p
  change V qs % 2 = 1 at q
  have odd : (U qs * V qs)%2 = 1 := by
    rw [Int.mul_emod,p,q]; decide
  rw [←t,n] at odd
  omega
end Interp

theorem no37 : ¬ HasCover 75 37 := no37_of_cov Interp.cov18

theorem lower38 {k : Nat} (h : HasCover 75 k) : 38 ≤ k :=
  lower38_of_cov Interp.cov18 h
end Queen75
