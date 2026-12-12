import Queen75.Scaled
/-!
# Second moments in the scaled parity classes

The parameters q, z and w are respectively the common variance numerator
for the row classes, the difference of the unscaled row sums and the
difference of the unscaled label sums.
-/
namespace Queen75.Full
open Queen75.Even

structure ScaleEnergy (qs : List Cell) (t v q z w : Int) : Prop where
  x0 : sq (X4 qs t 0) = 76*q + 380*((w-z)*(w-z))
  x1 : sq (X4 qs t 1) = 76*q + 380*((w+z)*(w+z))
  y0 : sq (Y4 qs v 0) = 76*q + 19*(z*z)
  y1 : sq (Y4 qs v 1) = 76*q + 19*(z*z)
  labels : 5*(sq (L4 qs t v 0) + sq (L4 qs t v 1)) =
    -1406*q + 133570*(w*w) + 126540*(z*z)
  changeL : sq (L4 qs t v 0) - sq (L4 qs t v 1) =
    76*(19*(sq (pieceL qs t 0) - sq (pieceL qs t 1)) - v*w)

theorem sq_shift (xs : List Int) (v q z : Int) (len : (centred xs v).length=19)
    (variance : 19*sq xs - xs.sum*xs.sum = q) (sum : (centred xs v).sum = 19*z) :
    sq (centred xs v) = 76*q + 19*(z*z) := by
  rw [centred,List.length_map] at len
  rw [centred_sum,len] at sum
  have eq : z = 2*xs.sum-v := by omega
  rw [sq_centred, len, eq, ← variance]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm xs.sum 2, Int.mul_left_comm v 2, Int.mul_comm xs.sum v]
  omega

theorem sq_labels (a b : List Int) (v w : Int) (la : (centred a v).length = 19)
    (lb : (centred b v).length = 19) (hw : a.sum - b.sum = w) :
    sq (centred a v) - sq (centred b v) =
      76*(19*(sq a - sq b) - v*w) := by
  rw [centred, List.length_map] at la lb
  rw [sq_centred, sq_centred, la, lb, ← hw, Int.mul_sub v]
  omega

theorem sq_column {xs ys ls : List Int} {q z w : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : ZI.Cover xs ys ls ls)
    (lx : xs.length=20) (ly : ys.length=19) (ll : ls.length=19)
    (sx : xs.sum=0) (sy : ys.sum=19*z) (sl : ls.sum=19*w)
    (ey : sq ys = 76*q + 19*(z*z)) :
    sq xs = 76*q + 380*((w-z)*(w-z)) := by
  have h := ZI.odd_energy nx ny cov lx ly ll sx
  rw [ey,sy,sl,← Int.mul_sub 19 w z] at h
  simp only [Int.mul_assoc, Int.mul_left_comm z 19, Int.mul_left_comm (w-z) 19] at h
  omega

private theorem sum_append (a b : List Int) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Int.add_assoc]

private theorem sq_append (a b : List Int) :
    sq (a ++ b) = sq a + sq b := by
  unfold sq
  rw [List.map_append, sum_append]

private theorem aggregate {qs : List Cell} {t v : Int} (h : Scaled qs t v) :
    37 * (19 * (sq (X4 qs t 0) + sq (X4 qs t 1)) -
      20 * (sq (Y4 qs v 0) + sq (Y4 qs v 1))) =
      20 * (sq (L4 qs t v 0) + sq (L4 qs t v 1)) := by
  have lx : (X4 qs t 0 ++ X4 qs t 1).length=40 := by
    rw [List.length_append,h.lx 0 (by decide),h.lx 1 (by decide)]
  have ly : (Y4 qs v 0 ++ Y4 qs v 1).length=38 := by
    rw [List.length_append,h.ly 0 (by decide),h.ly 1 (by decide)]
  have ll : (L4 qs t v 0 ++ L4 qs t v 1).length=38 := by
    rw [List.length_append,h.ll 0 (by decide),h.ll 1 (by decide)]
  have sl : (L4 qs t v 0 ++ L4 qs t v 1).sum=0 := by
    rw [sum_append, h.sl0, h.sl1, Int.add_right_neg]
  have f := ZI.wide_energy h.all_nx h.all_ny h.all_cov lx ly ll ll
    (by rw [sum_append, h.sx, h.sx, Int.add_zero])
    (by rw [sum_append, h.sy0, h.sy1, Int.add_right_neg]) sl sl
  rw [sq_append, sq_append, sq_append] at f
  omega

theorem solve_labels {a b q z w : Int}
    (f : 37 * (19 * ((76*q+380*((w-z)*(w-z))) + (76*q+380*((w+z)*(w+z)))) -
        20 * ((76*q+19*(z*z)) + (76*q+19*(z*z)))) = 20 * (a+b)) :
    5*(a+b) = -1406*q + 133570*(w*w) + 126540*(z*z) := by
  have pm : (w-z)*(w-z) + (w+z)*(w+z) = 2*(w*w) + 2*(z*z) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    omega
  omega

/-- Apply the 20 by 19 identity twice with the same labels. Combining the
two results with the 40 by 38 identity determines the total label energy. -/
theorem Data.scale_energy {qs : List Cell} {r : List Int} {t v : Int}
    (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) :
    ScaleEnergy qs t v (19*sq (pieceY qs 0) - (pieceY qs 0).sum*(pieceY qs 0).sum)
      ((pieceY qs 0).sum - (pieceY qs 1).sum) ((pieceL qs t 0).sum - (pieceL qs t 1).sum) := by
  let q := 19*sq (pieceY qs 0) - (pieceY qs 0).sum*(pieceY qs 0).sum
  let z := (pieceY qs 0).sum - (pieceY qs 1).sum
  let w := (pieceL qs t 0).sum - (pieceL qs t 1).sum
  have h := d.scaled dom b r0 r1
  have y0 : sq (Y4 qs v 0) = 76*q + 19*(z*z) :=
    sq_shift _ v q z (h.ly 0 (by decide)) rfl h.sy0
  have neg : (Y4 qs v 1).sum = 19*(-z) := by rw [Int.mul_neg]; exact h.sy1
  have y1 : sq (Y4 qs v 1) = 76*q + 19*(z*z) := by
    have y := sq_shift _ v q (-z) (h.ly 1 (by decide))
      (d.variance dom b r0 r1).symm neg
    rw [Int.neg_mul_neg] at y
    exact y
  have x0 : sq (X4 qs t 0) = 76*q + 380*((w-z)*(w-z)) :=
    sq_column (q:=q) (z:=z) (w:=w) (h.nx 0) (h.ny 0) (h.cov 0 0)
      (h.lx 0 (by decide)) (h.ly 0 (by decide)) (h.ll 0 (by decide))
      (h.sx 0) h.sy0 h.sl0 y0
  have x1 : sq (X4 qs t 1) = 76*q + 380*((w+z)*(w+z)) := by
    have x := sq_column (q:=q) (z:= -z) (w:=w) (h.nx 1) (h.ny 1) (h.cov 1 1)
      (h.lx 1 (by decide)) (h.ly 1 (by decide)) (h.ll 0 (by decide))
      (h.sx 1) neg h.sl0 (by rw [Int.neg_mul_neg]; exact y1)
    rw [Int.sub_neg] at x
    exact x
  refine ⟨x0,x1,y0,y1,?_,sq_labels _ _ v w (h.ll 0 (by decide)) (h.ll 1 (by decide)) rfl⟩
  change 5*(sq (L4 qs t v 0) + sq (L4 qs t v 1)) = -1406*q + 133570*(w*w) + 126540*(z*z)
  have f := aggregate h
  rw [x0,x1,y0,y1] at f
  exact solve_labels f

end Queen75.Full
