import Queen75.FullVariance
import Queen75.QuarticData

namespace Queen75.Full
open Queen75.Even

variable {qs : List Cell} {r : List Int} {t v : Int}


/-- Equation (F) after centring the columns but keeping the original
rows. Undoing the vertical translation contributes a term 20v². -/
theorem Data.piece_F (d : Data qs r (2*t) v) :
    20*(sq (pieceL qs t 0)+sq (pieceL qs t 1)) =
      703*(sq (pieceX qs t 0)+sq (pieceX qs t 1)) -
      740*(sq (pieceY qs 0)+sq (pieceY qs 1))+20*v*v := by
  obtain ⟨_,_,ex,ey⟩ := d.accounting
  have px : sq (centred (cols qs) (19*(2*t))) =
      1444*(sq (pieceX qs t 0)+sq (pieceX qs t 1)) := by
    rw [sq_centred,ex,d.sx,d.nx]
    simp only [Int.mul_sub,Int.mul_assoc,Int.mul_left_comm t 20,
      Int.mul_left_comm t 19,Int.mul_left_comm t 2]
    omega
  have py : sq (centred (rows qs) v) =
      1444*(sq (pieceY qs 0)+sq (pieceY qs 1)) - 38*(v*v) := by
    rw [sq_centred,ey,d.sy,d.ny]; omega
  have e := d.energy
  have g := d.piece_total
  have f := d.equation_F
  rw [total,px,py] at e
  rw [px,py] at f
  simp only [Int.mul_assoc,Int.mul_left_comm v 2,Int.mul_left_comm t 19,
    Int.mul_left_comm t 2] at e g ⊢
  have pl : sq (centred (diff qs) (v-19*(2*t))) = 1444*(sq (pieceL qs t 0)+sq (pieceL qs t 1))-38*(v*v) := by
    clear ex ey px py f
    omega
  rw [pl] at f
  clear ex ey px py e g pl
  omega


private theorem sum_sq (a b : Int) :
    (a+b)*(a+b) + (a-b)*(a-b) = 2*(a*a+b*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

theorem variance_aggregate {a b c e x y u p q z w v : Int}
    (s : a+b=v) (s' : c+e=v) (hz : z=a-b) (hw : w=c-e)
    (h0 : 19*x = 19*u-a*a + 20*((c-a)*(c-a)))
    (h1 : 19*y = 19*u-a*a + 20*((e-a)*(e-a)))
    (hq : q = 19*u-a*a) (hq' : q = 19*p-b*b) :
    19*(x+y) = 2*q + 10*(w*w+z*z) ∧ 38*(u+p) = 4*q+v*v+z*z := by
  have l := sum_sq (c-a) (e-a)
  rw [show c-a+(e-a) = -z by omega, Int.neg_mul_neg,
    show c-a-(e-a) = w by omega] at l
  have m := sum_sq a b
  rw [s,← hz] at m
  omega

theorem variance_eliminate {q x y l w z v t u : Int}
    (hx : 19*x = 2*q + 10*(w*w+z*z))
    (hy : 38*y = 4*q+v*v+z*z)
    (f : 20*l = 703*x - 740*y + 20*v*v)
    (g : x+y+l = 70300+u+4*v*v-78*t*t) :
    6*q+7230*w*w+6870*z*z = 380*(70300+u-78*t*t)+1500*v*v := by
  simp only [Int.mul_assoc] at f g ⊢
  have h : 723*x-720*y = 20*(70300+u-78*(t*t))+60*(v*v) := by omega
  clear f g
  omega

/-- Eliminate the three second moments from (E), (F), and the four
parity instances of equation (9). -/
private theorem balance (d : Data qs r (2*t) v) (dom : Dominates 75 qs)
    (b : Balanced19 qs) (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19)
    (q z w : Int) (hq : q = 19*sq (pieceY qs 0)-(pieceY qs 0).sum*(pieceY qs 0).sum)
    (hz : z = (pieceY qs 0).sum-(pieceY qs 1).sum)
    (hw : w = (pieceL qs t 0).sum-(pieceL qs t 1).sum) :
    6*q+7230*w*w+6870*z*z = 380*(70300+sq r-78*t*t)+1500*v*v := by
  have h0 := d.piece_energy dom b r0 r1 0 0 (by decide) (by decide)
  have h1 := d.piece_energy dom b r0 r1 1 0 (by decide) (by decide)
  rw [show ((0:Int)+0)%2 = 0 by decide] at h0
  rw [show ((1:Int)+0)%2 = 1 by decide] at h1
  obtain ⟨sa,sc,_⟩ := d.accounting
  obtain ⟨hx,hy⟩ := variance_aggregate sa sc hz hw h0 h1 hq (hq.trans (d.variance dom b r0 r1))
  apply variance_eliminate hx hy d.piece_F
  simp only [← Int.add_assoc]
  exact d.piece_total


private theorem nn_square (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]; omega

private theorem small_square {x y : Int} (h : -y ≤ x) (g : x ≤ y) : x*x ≤ y*y := by
  have a := Int.mul_self_le_mul_self (show 0 ≤ (x.natAbs:Int) by omega)
    (show (x.natAbs:Int) ≤ y by omega)
  rw [← Int.natCast_mul, Int.natAbs_mul_self] at a
  exact a

private theorem small_base {x y : Int} (hy : 0 ≤ y) (h : x*x < y*y) :
    -y < x ∧ x < y := by
  by_cases h1 : x < y
  · have hn : -y < x := by
      by_cases h2 : y ≤ -x
      · have hh := Int.mul_self_le_mul_self hy h2
        rw [Int.neg_mul_neg] at hh
        omega
      · omega
    exact ⟨hn,h1⟩
  · have := Int.mul_self_le_mul_self hy (show y ≤ x by omega)
    omega

private theorem nn_sq (xs : List Int) : 0 ≤ sq xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Int.add_nonneg (nn_square x) ih

private theorem limit_sq {xs : List Int} (hr : ∀ x ∈ xs, -37 ≤ x ∧ x ≤ 37) :
    sq xs ≤ 1369*(xs.length:Int) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    have hx := hr x List.mem_cons_self
    have := small_square hx.1 hx.2
    change x*x+sq xs ≤ _
    rw [List.length_cons]
    omega

private theorem limit_r (d : Data qs r (2*t) v) (ok : Legal 75 qs) :
    0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300 := by
  have hr : ∀ x ∈ r, -37 ≤ x ∧ x ≤ 37 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (d.rsub hx)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have := (ok.2 p hp).1
    omega
  have sqr := limit_sq hr
  rw [d.nr] at sqr
  have h := d.cauchy
  have nn := nn_square t
  simp only [Int.mul_assoc,Int.mul_left_comm t 2] at h ⊢
  omega

theorem variance_limit_q {xs : List Int} (hl : xs.length = 19)
    (hr : ∀ y ∈ xs, -37 ≤ y ∧ y ≤ 37) :
    0 ≤ 19*sq xs - xs.sum*xs.sum ∧ 19*sq xs - xs.sum*xs.sum ≤ 500000 := by
  have hi := limit_sq hr
  rw [hl] at hi
  have lo := nn_sq (centred xs (2*xs.sum))
  rw [sq_centred,hl] at lo
  simp only [Int.mul_assoc,Int.mul_left_comm xs.sum 2] at lo
  have := nn_square xs.sum
  omega

private theorem congr_square {x y : Int} (h : x%19=y%19) : (x*x)%19=(y*y)%19 := by
  rw [Int.mul_emod,Int.mul_emod y,h]

theorem variance_modular {a b c e q w z v u : Int}
    (s : a+b=v) (s' : c+e=v) (hz : z=a-b) (hw : w=c-e)
    (hq : q = 19*u-a*a)
    (dv : (19:Int) ∣ a-b ∧ ((19:Int) ∣ c ∨ (19:Int) ∣ e))
    (hv : v%2 = 1) (bv : -18 ≤ v ∧ v ≤ 18) :
    z%19=0 ∧ z%2=1 ∧ w%2=1 ∧ w%19≠0 ∧
    ((v-w)%38=0 ∨ (v+w)%38=0) ∧ (4*q+w*w)%19=0 := by
  simp only [Int.dvd_iff_emod_eq_zero] at dv
  have vw : (v-w)%38=0 ∨ (v+w)%38=0 := by omega
  refine ⟨by omega,by omega,by omega,by omega,vw,?_⟩
  have hy := congr_square (x := 2*a) (y := v) (by omega)
  have hx : (w*w)%19=(v*v)%19 := by
    rcases vw with h|h
    · exact congr_square (by omega)
    · rw [← Int.neg_mul_neg w]
      exact congr_square (by omega)
  rw [Int.mul_assoc 2,Int.mul_left_comm a 2] at hy
  omega


theorem variance_limit_zw {q z w u v t : Int} (hq : 0 ≤ q)
    (hz : z%19=0) (zo : z%2=1) (hv : -18 ≤ v ∧ v ≤ 18)
    (hu : u-78*t*t ≤ 4300)
    (he : 6*q+7230*w*w+6870*z*z = 380*(70300+u-78*t*t)+1500*v*v) :
    (z = 19 ∨ z = -19 ∨ z = 57 ∨ z = -57) ∧ (-73 ≤ w ∧ w ≤ 73) ∧ q%5=0 := by
  have vz := nn_square z
  have vw := nn_square w
  have vv := small_square hv.1 hv.2
  simp only [Int.mul_assoc] at he hu
  have zlim := small_base (x := z) (y := 76) (by decide) (by omega)
  have wlim := small_base (x := w) (y := 74) (by decide) (by omega)
  omega

/-- The board data satisfy the size, congruence, and second moment
conditions for the final arithmetic test. -/
theorem Data.quartic_bounds (d : Data qs r (2*t) v) (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) (hv : v%2 = 1) :
    QuarticData (19*sq (pieceY qs 0) - (pieceY qs 0).sum*(pieceY qs 0).sum)
      ((pieceY qs 0).sum - (pieceY qs 1).sum)
      ((pieceL qs t 0).sum - (pieceL qs t 1).sum) v t r := by
  have nr := limit_r d ok
  have acc := balance d dom b r0 r1 _ _ _ rfl rfl rfl
  obtain ⟨_,_,_,_,_,hl,_⟩ := d.pieces dom b r0 r1 0 0 (by decide) (by decide)
  have hq := variance_limit_q hl (fun _ hy => ⟨(pieceY_range hy).1,(pieceY_range hy).2.1⟩)
  have dv := d.variance_dvd dom b r0 r1 hv
  obtain ⟨sy,sl,_⟩ := d.accounting
  obtain ⟨zm,zo,wo,nw,vw,m⟩ :=
    variance_modular (u := sq (pieceY qs 0)) sy sl rfl rfl rfl dv hv d.bv
  obtain ⟨hz,hw,mod5⟩ := variance_limit_zw hq.1 zm zo d.bv nr.2 acc
  exact ⟨hq,hz,hw,wo,nw,m,mod5,d.bv,vw,by have := d.bh; omega,
    d.nr,by have := d.sr; omega,nr,acc⟩

end Queen75.Full
