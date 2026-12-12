import Queen75.NineteenBoard
import Queen75.FullQuartic

/-!
# Joining the four parity products in II.2

The full 38 by 39 rectangle uses the same origin and diagonal signs as
the four smaller products. The two pieces of each list are disjoint by
parity. Their power sums can therefore be used directly in interpolation.
-/
namespace Queen75.Nineteen
open Queen75.Imbalance Queen75.ZI

variable {Z T R K H : List Int} {p : Int}

theorem Grid.gc (g : Grid Z T R K H p) :
    Cover (Z ++ R) (Z ++ T) (K ++ H) (K ++ H) := by
  intro y hy x hx
  have f : K ⊆ K ++ H := fun _ h => List.mem_append.mpr (.inl h)
  have s : H ⊆ K ++ H := fun _ h => List.mem_append.mpr (.inr h)
  rcases List.mem_append.mp hy with hy|hy <;> rcases List.mem_append.mp hx with hx|hx
  · exact (g.zz y hy x hx).imp (fun h => f h) (fun h => f h)
  · exact (g.tz y hy x hx).imp (fun h => s h) (fun h => s h)
  · exact (g.zr y hy x hx).imp (fun h => s h) (fun h => s h)
  · exact (g.tr y hy x hx).imp (fun h => f h) (fun h => f h)

private theorem join_nd {xs ys : List Int} {q : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (px : ∀ x ∈ xs, x%2 = q)
    (py : ∀ y ∈ ys, y%2 = 1-q) : (xs ++ ys).Nodup := by
  rw [List.Nodup,List.pairwise_append]
  refine ⟨nx,ny,?_⟩
  intro x hx y hy e
  have := px x hx
  have := py y hy
  omega

theorem Grid.gn (g : Grid Z T R K H p) :
    (Z ++ R).Nodup ∧ (Z ++ T).Nodup ∧ (K ++ H).Nodup :=
  ⟨join_nd g.nz g.nr g.pz g.pr,join_nd g.nz g.nt g.pz g.pt,
    join_nd g.nk g.nh g.pk g.ph⟩

private theorem cube_zero {xs : List Int} (nd : xs.Nodup) (sym : Symmetric xs) :
    cube xs = 0 :=
  Full.odd_sum nd sym (fun x => x^3)
    (by intro x; simp [Int.pow_succ,Int.pow_zero,Int.mul_neg,Int.neg_mul])

theorem Grid.cubes (g : Grid Z T R K H p) :
    cube Z = 0 ∧ cube R = 0 ∧ cube K = 0 :=
  ⟨cube_zero g.nz g.sz,cube_zero g.nr g.sr,cube_zero g.nk g.sk⟩

end Queen75.Nineteen
