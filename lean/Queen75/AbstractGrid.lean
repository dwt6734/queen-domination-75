import Queen75.Scaled
import Queen75.FullVariance
import Queen75.QuarticData

namespace Queen75.Full
open Queen75.Even Queen75.Imbalance
/-- A 40 by 38 covered grid. The horizontal origin is the common
reflection centre. We retain the original vertical coordinates. -/
structure AbstractGrid (X Y L : Int → List Int) (v : Int) : Prop where
  cov : ∀ i j, 0 ≤ i ∧ i ≤ 1 → 0 ≤ j ∧ j ≤ 1 →
    ZI.Cover (X i) (Y j) (L ((i+j)%2)) (L ((i+j)%2))
  nx : (X 0 ++ X 1).Nodup
  ny : (Y 0 ++ Y 1).Nodup
  lx : ∀ i, 0 ≤ i ∧ i ≤ 1 → (X i).length = 20
  ly : ∀ i, 0 ≤ i ∧ i ≤ 1 → (Y i).length = 19
  ll : ∀ i, 0 ≤ i ∧ i ≤ 1 → (L i).length = 19
  sym : ∀ i, 0 ≤ i ∧ i ≤ 1 → Symmetric (X i)
  sy : (Y 0).sum + (Y 1).sum = v
  sl : (L 0).sum + (L 1).sum = v

variable {X Y L : Int → List Int} {v : Int}

private theorem piece_nd {A : Int → List Int} (nd : (A 0 ++ A 1).Nodup)
    (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) : (A i).Nodup := by
  obtain ⟨n0,n1,_⟩ := List.pairwise_append.mp nd
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact n0
  · exact n1

theorem AbstractGrid.nx_piece (g : AbstractGrid X Y L v) (i : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) : (X i).Nodup := piece_nd (A:=X) g.nx i hi

theorem AbstractGrid.ny_piece (g : AbstractGrid X Y L v) (j : Int)
    (hj : 0 ≤ j ∧ j ≤ 1) : (Y j).Nodup := piece_nd (A:=Y) g.ny j hj

theorem AbstractGrid.sx (g : AbstractGrid X Y L v) (i : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) : (X i).sum = 0 := by
  simpa only [List.map_id_fun,id_eq] using
    odd_sum (g.nx_piece i hi) (g.sym i hi) id (fun _ => rfl)

private theorem choose_piece (A : Int → List Int) {x : Int} (h : x ∈ A 0 ++ A 1) :
    ∃ i, (0 ≤ i ∧ i ≤ 1) ∧ x ∈ A i := by
  rcases List.mem_append.mp h with h0|h1
  · exact ⟨0,by decide,h0⟩
  · exact ⟨1,by decide,h1⟩

theorem AbstractGrid.total_cover (g : AbstractGrid X Y L v) :
    ZI.Cover (X 0 ++ X 1) (Y 0 ++ Y 1) (L 0 ++ L 1) (L 0 ++ L 1) := by
  intro x hx y hy
  obtain ⟨i,hi,xi⟩ := choose_piece X hx
  obtain ⟨j,hj,yj⟩ := choose_piece Y hy
  have sub : L ((i+j)%2) ⊆ L 0 ++ L 1 := by
    intro z hz
    rcases (show (i+j)%2 = 0 ∨ (i+j)%2 = 1 by omega) with e|e <;> rw [e] at hz
    · exact List.mem_append.mpr (.inl hz)
    · exact List.mem_append.mpr (.inr hz)
  exact (g.cov i j hi hj x xi y yj).imp (fun h => sub h) (fun h => sub h)

theorem AbstractGrid.piece_energy (g : AbstractGrid X Y L v) (i j : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    19*sq (X i) = 19*sq (Y j) - (Y j).sum*(Y j).sum +
      20*(((L ((i+j)%2)).sum - (Y j).sum) * ((L ((i+j)%2)).sum - (Y j).sum)) :=
  ZI.odd_energy (g.nx_piece i hi) (g.ny_piece j hj) (g.cov i j hi hj)
    (g.lx i hi) (g.ly j hj) (g.ll _ (by omega)) (g.sx i hi)

theorem AbstractGrid.variance (g : AbstractGrid X Y L v) :
    19*sq (Y 0) - (Y 0).sum*(Y 0).sum = 19*sq (Y 1) - (Y 1).sum*(Y 1).sum := by
  have x := g.piece_energy 0 0 (by decide) (by decide)
  have y := g.piece_energy 0 1 (by decide) (by decide)
  have eq : (L 1).sum - (Y 1).sum = -((L 0).sum - (Y 0).sum) := by
    have := g.sy
    have := g.sl
    omega
  rw [show ((0:Int)+1)%2 = 1 by decide,eq,Int.neg_mul_neg] at y
  rw [show ((0:Int)+0)%2 = 0 by decide] at x
  omega

end Queen75.Full
