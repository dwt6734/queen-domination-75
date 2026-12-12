import Queen75.HighMoments
import Queen75.ScaleEnergy
import Queen75.FullBounds
import Queen75.FullReduction
import Queen75.QuarticEnd
import Queen75.Eliminate

/-!
# Excluding a 40 by 38 grid of vacant lines

The four 20 by 19 parity grids share one coordinate system.  Each
provides one cubic equation and two quartic equations. The full grid
provides two further quartics in the sums of the same moments.
-/
namespace Queen75.Full
open Queen75.ZI Queen75.Even

theorem piece_eq {xs ys ls : List Int} {a c : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : xs.length = 20) (ly : ys.length = 19) (ll : ls.length = 19)
    (sx : xs.sum = 0) (cx : cube xs = 0) (sy : ys.sum = a) (sl : ls.sum = c) :
    LocalEq (sq xs) (fourth xs) a (sq ys) (cube ys) (fourth ys)
      c (sq ls) (cube ls) (fourth ls) := by
  rw [← sy, ← sl]
  exact ⟨B3_zero nx ny cov lx ly ll sx cx,
         B4_zero nx ny cov lx ly ll sx cx,
         B4r_zero nx ny cov lx ly ll sx cx⟩

theorem join_sum (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.sum_cons, ih, List.sum_cons, Int.add_assoc]

theorem join_sq (xs ys : List Int) : sq (xs ++ ys) = sq xs + sq ys := by
  rw [sq, List.map_append, join_sum]
  rfl

theorem join_cube (xs ys : List Int) : cube (xs ++ ys) = cube xs + cube ys := by
  rw [cube, List.map_append, join_sum]
  rfl

theorem join_fourth (xs ys : List Int) :
    fourth (xs ++ ys) = fourth xs + fourth ys := by
  rw [fourth, List.map_append, join_sum]
  rfl

private theorem full_eq {qs : List Cell} {t v : Int} (s : Scaled qs t v) :
    GlobalEq (sq (X4 qs t 0) + sq (X4 qs t 1))
      (fourth (X4 qs t 0) + fourth (X4 qs t 1)) 0
      (sq (Y4 qs v 0) + sq (Y4 qs v 1))
      (cube (Y4 qs v 0) + cube (Y4 qs v 1))
      (fourth (Y4 qs v 0) + fourth (Y4 qs v 1)) 0
      (sq (L4 qs t v 0) + sq (L4 qs t v 1))
      (cube (L4 qs t v 0) + cube (L4 qs t v 1))
      (fourth (L4 qs t v 0) + fourth (L4 qs t v 1)) := by
  have lx : (X4 qs t 0 ++ X4 qs t 1).length=40 := by
    rw [List.length_append,s.lx 0 (by decide),s.lx 1 (by decide)]
  have ly : (Y4 qs v 0 ++ Y4 qs v 1).length=38 := by
    rw [List.length_append,s.ly 0 (by decide),s.ly 1 (by decide)]
  have ll : (L4 qs t v 0 ++ L4 qs t v 1).length=38 := by
    rw [List.length_append,s.ll 0 (by decide),s.ll 1 (by decide)]
  have sx : (X4 qs t 0 ++ X4 qs t 1).sum=0 := by
    rw [join_sum, s.sx, s.sx, Int.add_zero]
  have cx : cube (X4 qs t 0 ++ X4 qs t 1) = 0 := by
    rw [join_cube, s.cx, s.cx, Int.add_zero]
  have g := G4_zero s.all_nx s.all_ny s.all_cov lx ly ll sx cx
  have g' := G4r_zero s.all_nx s.all_ny s.all_cov lx ly ll sx cx
  simp only [join_sum,join_sq,join_cube,join_fourth,s.sy0,s.sy1,s.sl0,s.sl1,
    Int.add_right_neg] at g g'
  exact ⟨g,g'⟩

private theorem impossible_split {qs : List Cell} {r : List Int} {t v : Int}
    (d : Data qs r (2*t) v) (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19)
    (hv : v%2=1) : False := by
  have s := d.scaled dom bal r0 r1
  have e := d.scale_energy dom bal r0 r1
  have data := d.quartic_bounds ok dom bal r0 r1 hv
  have lx0 := s.lx 0 (by decide)
  have lx1 := s.lx 1 (by decide)
  have ly0 := s.ly 0 (by decide)
  have ly1 := s.ly 1 (by decide)
  have ll0 := s.ll 0 (by decide)
  have ll1 := s.ll 1 (by decide)
  have q00 := piece_eq (s.nx 0) (s.ny 0) (s.cov 0 0) lx0 ly0 ll0 (s.sx 0) (s.cx 0) s.sy0 s.sl0
  have q01 := piece_eq (s.nx 0) (s.ny 1) (s.cov 0 1) lx0 ly1 ll1 (s.sx 0) (s.cx 0) s.sy1 s.sl1
  have q10 := piece_eq (s.nx 1) (s.ny 0) (s.cov 1 0) lx1 ly0 ll1 (s.sx 1) (s.cx 1) s.sy0 s.sl1
  have q11 := piece_eq (s.nx 1) (s.ny 1) (s.cov 1 1) lx1 ly1 ll0 (s.sx 1) (s.cx 1) s.sy1 s.sl0
  have result := eliminate e.x0 e.x1 e.y0 e.y1 e.labels e.changeL
    q00 q01 q10 q11 (full_eq s)
  exact quartic_end _ data result

/-- A balanced dominating placement of size 38 cannot have forty vacant
columns and thirty-eight vacant rows. -/
theorem no_full {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (bal : Balanced19 qs) (hk : qs.length = 38)
    (hx : (vacant 75 (qs.map Prod.fst)).length = 40)
    (hy : (vacant 75 (qs.map Prod.snd)).length = 38) : False := by
  obtain ⟨r,h,v,d⟩ := full_moments ok dom hk hx hy
  obtain ⟨_,_,r0,r1,even,odd⟩ := d.only_split ok dom bal
  rw [show h = 2*(h/2) by omega] at d
  exact impossible_split d ok dom bal r0 r1 odd

end Queen75.Full
