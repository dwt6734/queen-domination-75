import Queen75.AbstractGrid
import Queen75.FullQuartic

/-!
# The quartic obstruction for six lists

Only the four subgrid covers and the numerical hypotheses of QuarticData
are needed here. In particular, the lists need not arise as the vacant
lines and diagonal labels of a board.
-/
namespace Queen75.Full
open Queen75.Even Queen75.ZI

variable {X Y L : Int → List Int} {v t : Int} {r : List Int}

private def scale_axis (X : Int → List Int) (a i : Int) := centred (X i) a

private theorem scale_nd {A : Int → List Int} (a : Int) (nd : (A 0 ++ A 1).Nodup) :
    (scale_axis A a 0 ++ scale_axis A a 1).Nodup := by
  unfold scale_axis centred
  rw [← List.map_append]
  exact centred_nd nd a

private theorem scaled_pair {A : Int → List Int}
    (len : ∀ i, 0 ≤ i ∧ i ≤ 1 → (A i).length = 19)
    (sum : (A 0).sum + (A 1).sum = v) :
    (scale_axis A v 0).sum = 19*((A 0).sum-(A 1).sum) ∧
    (scale_axis A v 1).sum = -(19*((A 0).sum-(A 1).sum)) :=
  first_pair _ _ v (by simp [centred,len 0 (by decide)])
    (by simp [centred,len 1 (by decide)]) sum

/-- Scale all six lists by 38, then translate rows and labels by -v. -/
private theorem recenter (g : AbstractGrid X Y L v) :
    AbstractGrid (scale_axis X 0) (scale_axis Y v) (scale_axis L v) 0 := by
  refine ⟨?_,scale_nd 0 g.nx,scale_nd v g.ny,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rcases g.cov i j hi hj a ha b hb with hd|hs
    · exact .inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,hs,by omega⟩)
  · intro i hi; simp [scale_axis,centred,g.lx i hi]
  · intro i hi; simp [scale_axis,centred,g.ly i hi]
  · intro i hi; simp [scale_axis,centred,g.ll i hi]
  · intro i hi x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨-a,g.sym i hi a ha,by omega⟩
  · obtain ⟨y0,y1⟩ := scaled_pair g.ly g.sy
    rw [y0,y1,Int.add_right_neg]
  · obtain ⟨l0,l1⟩ := scaled_pair g.ll g.sl
    rw [l0,l1,Int.add_right_neg]

private theorem column_cube (g : AbstractGrid X Y L v) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    cube (X i) = 0 :=
  odd_sum (g.nx_piece i hi) (g.sym i hi) (fun x => x^3)
    (by intro x; simp [Int.pow_succ, Int.pow_zero, Int.mul_neg, Int.neg_mul])

/-- The centred combined rectangle supplies one second-moment and two
fourth-moment equations. -/
private theorem aggregate_eq (g : AbstractGrid X Y L 0) :
    37*(19*(sq (X 0)+sq (X 1)) - 20*(sq (Y 0)+sq (Y 1))) =
      20*(sq (L 0)+sq (L 1)) ∧
    GlobalEq (sq (X 0)+sq (X 1)) (fourth (X 0)+fourth (X 1))
      0 (sq (Y 0)+sq (Y 1)) (cube (Y 0)+cube (Y 1)) (fourth (Y 0)+fourth (Y 1))
      0 (sq (L 0)+sq (L 1)) (cube (L 0)+cube (L 1)) (fourth (L 0)+fourth (L 1)) := by
  have lx : (X 0 ++ X 1).length = 40 := by
    rw [List.length_append, g.lx 0 (by decide), g.lx 1 (by decide)]
  have ly : (Y 0 ++ Y 1).length = 38 := by
    rw [List.length_append, g.ly 0 (by decide), g.ly 1 (by decide)]
  have ll : (L 0 ++ L 1).length = 38 := by
    rw [List.length_append, g.ll 0 (by decide), g.ll 1 (by decide)]
  have sx : (X 0 ++ X 1).sum = 0 := by
    rw [join_sum,g.sx 0 (by decide),g.sx 1 (by decide),Int.add_zero]
  have cx : cube (X 0 ++ X 1) = 0 := by
    rw [join_cube,column_cube g 0 (by decide),column_cube g 1 (by decide),Int.add_zero]
  have sy := (join_sum (Y 0) (Y 1)).trans g.sy
  have sl := (join_sum (L 0) (L 1)).trans g.sl
  have f := wide_energy g.nx g.ny g.total_cover lx ly ll ll sx sy sl sl
  have a := G4_zero g.nx g.ny g.total_cover lx ly ll sx cx
  have b := G4r_zero g.nx g.ny g.total_cover lx ly ll sx cx
  simp only [join_sq,join_cube,join_fourth,sy,sl] at f a b
  refine ⟨?_,a,b⟩
  clear a b
  omega

private theorem local_eq (g : AbstractGrid X Y L 0) (i j k : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) (hk : (i+j)%2 = k)
    {a c : Int} (sy : (Y j).sum = a) (sl : (L k).sum = c) :
    LocalEq (sq (X i)) (fourth (X i)) a (sq (Y j)) (cube (Y j)) (fourth (Y j))
      c (sq (L k)) (cube (L k)) (fourth (L k)) := by
  subst k
  exact piece_eq (g.nx_piece i hi) (g.ny_piece j hj) (g.cov i j hi hj)
    (g.lx i hi) (g.ly j hj) (g.ll _ (by omega)) (g.sx i hi) (column_cube g i hi) sy sl

private theorem finish {q z w h : Int} (g : AbstractGrid X Y L 0)
    (data : QuarticData q z w v t r)
    (sy0 : (Y 0).sum = 19*z) (sy1 : (Y 1).sum = -(19*z))
    (sl0 : (L 0).sum = 19*w) (sl1 : (L 1).sum = -(19*w))
    (y0 : sq (Y 0) = 76*q+19*(z*z)) (y1 : sq (Y 1) = 76*q+19*(z*z))
    (diff : sq (L 0) - sq (L 1) = 76*h) : False := by
  have x0 := sq_column (g.nx_piece 0 (by decide)) (g.ny_piece 0 (by decide))
    (g.cov 0 0 (by decide) (by decide)) (g.lx 0 (by decide)) (g.ly 0 (by decide))
    (g.ll 0 (by decide)) (g.sx 0 (by decide)) sy0 sl0 y0
  have x1 := sq_column (z:= -z) (w:=w) (q:=q)
    (g.nx_piece 1 (by decide)) (g.ny_piece 1 (by decide))
    (g.cov 1 1 (by decide) (by decide)) (g.lx 1 (by decide)) (g.ly 1 (by decide))
    (g.ll 0 (by decide)) (g.sx 1 (by decide)) (by rw [Int.mul_neg]; exact sy1) sl0
    (by rw [Int.neg_mul_neg]; exact y1)
  rw [Int.sub_neg] at x1
  obtain ⟨f,full⟩ := aggregate_eq g
  rw [x0,x1,y0,y1] at f
  have ep := solve_labels f
  have s00 := local_eq g 0 0 0 (by decide) (by decide) rfl sy0 sl0
  have s01 := local_eq g 0 1 1 (by decide) (by decide) rfl sy1 sl1
  have s10 := local_eq g 1 0 1 (by decide) (by decide) rfl sy0 sl1
  have s11 := local_eq g 1 1 0 (by decide) (by decide) rfl sy1 sl0
  exact quartic_end h data (eliminate x0 x1 y0 y1 ep diff s00 s01 s10 s11 full)

/-- The quartic obstruction depends only on the grid and its moment data. -/
theorem AbstractGrid.impossible (g : AbstractGrid X Y L v)
    (data : QuarticData (19*sq (Y 0) - (Y 0).sum*(Y 0).sum)
      ((Y 0).sum - (Y 1).sum) ((L 0).sum - (L 1).sum) v t r) : False := by
  let q := 19*sq (Y 0) - (Y 0).sum*(Y 0).sum
  let z := (Y 0).sum - (Y 1).sum
  let w := (L 0).sum - (L 1).sum
  have s := recenter g
  obtain ⟨sy0,sy1⟩ := scaled_pair g.ly g.sy
  obtain ⟨sl0,sl1⟩ := scaled_pair g.ll g.sl
  have y0 := sq_shift (Y 0) v q z (s.ly 0 (by decide)) rfl sy0
  have y1 := sq_shift (Y 1) v q (-z) (s.ly 1 (by decide)) g.variance.symm
    (by rw [Int.mul_neg]; exact sy1)
  rw [Int.neg_mul_neg] at y1
  have diff := sq_labels (L 0) (L 1) v w (s.ll 0 (by decide)) (s.ll 1 (by decide)) rfl
  exact finish s data sy0 sy1 sl0 sl1 y0 y1 diff

end Queen75.Full
