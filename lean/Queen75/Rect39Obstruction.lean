import Queen75.Rect39Scalar

/-!
# The last aligned case

The two repeated occurrences are kept separately. Their coordinates
may agree. Only the first two moments and the step certificate enter
this argument, with no reconstruction of any diagonal list.
-/
namespace Queen75.Rect39
open Queen75.Even (sq)
set_option maxHeartbeats 2000000

private theorem zero_energy (l : List Int) :
    0 ≤ sq l ∧ (sq l = 0 → ∀ x ∈ l, x=0) := by
  induction l with
  | nil => simp [sq]
  | cons x l ih =>
    rw [show sq (x::l)=x*x+sq l by rfl]
    have := nonneg x
    refine ⟨Int.add_nonneg this ih.1,?_⟩
    intro eq z hz
    rcases List.mem_cons.mp hz with rfl|h
    · have : z*z=0 := by omega
      simpa using Int.mul_eq_zero.mp this
    exact ih.2 (by omega) _ h

private theorem positive {H : List Int} (n : H.Nodup) (l : H.length=19) : sq H ≠ 0 := by
  intro h
  have e := size_subset n (show H ⊆ [0] from fun x hx =>
    List.mem_singleton.mpr ((zero_energy H).2 h _ hx))
  rw [l,List.length_singleton] at e
  omega

variable {X T Y R H J K : List Int} {u : Int}

/-- The model and the two actual repeated board columns cannot coexist. -/
theorem Centred.impossible (g : Centred X T Y R H J K u)
    {a t p q : Int} (ac : -18 ≤ a ∧ a ≤ 18) (hc : -37 ≤ -Y.sum ∧ -Y.sum ≤ 37)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (su : p+q = 77*a+T.sum+u) (uv : u=T.sum-2*(-Y.sum)+75*t)
    (energy : 2*(sq X + sq T + sq Y + sq R + sq H) + sq J + sq K =
      2*(70300+75*(a*a+t*t)+(p-a)*(p-a)+(q-a)*(q-a))) : False := by
  obtain ⟨d,ha,hh⟩ := g.step
  have nz : d≠0 := by
    intro z
    rw [z] at hh
    exact positive g.nh g.lh hh
  apply no_scalars ac hc ha nz hp hq su uv
  have h := g.total
  rw [energy,hh] at h
  apply Int.eq_of_mul_eq_mul_left (show (20:Int) ≠ 0 by decide)
  rw [show -Y.sum-75*t=T.sum-(-Y.sum)-u by omega]
  calc
    _ = 10*(76*T.sum^2 + 80*(-Y.sum)^2 - 4*T.sum*(-Y.sum) - 4*T.sum*u +
      4*(-Y.sum)*u + 4*u^2) - 3*(2280*d^2) := by int_ring
    _ = _ := by rw [← h]; int_ring

end Queen75.Rect39
