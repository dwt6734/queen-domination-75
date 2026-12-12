import Queen75.Rect39Cubic
import Queen75.Rect39Fourth
import Queen75.Rect39Full

/-!
# Eliminating the third and fourth power sums

The weighted combination first removes the seven fourth powers,
then the six remaining third powers. Only the second moments are
needed to evaluate the residual polynomial.
-/
namespace Queen75.Rect39
set_option maxHeartbeats 92000000
set_option maxRecDepth 64000
variable {X T Y R H J K : List Int} {u : Int}

def Series.residual (d : Series) : Int :=
  -2414967580*d.A^4 - 4916624254*d.A^3*d.C + 2993745560*d.A^3*d.U + 3552611997*d.A^2*d.C^2 +
    23295643134*d.A^2*d.C*d.U + 230190130*d.A^2*d.H - 590183350*d.A^2*d.J + 794962250*d.A^2*d.K +
    6867770235*d.A^2*d.R - 3942386380*d.A^2*d.T + 1535483920*d.A^2*d.U^2 - 4579959095*d.A^2*d.X +
    2438681350*d.A^2*d.Y - 1439679580*d.A*d.C^3 - 11033635160*d.A*d.C^2*d.U + 43221960*d.A*d.C*d.H +
    4300382720*d.A*d.C*d.J - 4238113160*d.A*d.C*d.K - 409565340*d.A*d.C*d.R - 4333942294*d.A*d.C*d.T
    - 25733878880*d.A*d.C*d.U^2 - 4620983854*d.A*d.C*d.X + 9610145660*d.A*d.C*d.Y -
    622918800*d.A*d.H*d.U + 502652400*d.A*d.J*d.U - 1286742000*d.A*d.K*d.U - 17061016800*d.A*d.R*d.U
    + 7884772760*d.A*d.T*d.U - 2010609600*d.A*d.U^3 + 14682881320*d.A*d.U*d.X -
    8032075200*d.A*d.U*d.Y - 3573817120*d.C^4 + 1439679580*d.C^3*d.U + 3223279890*d.C^2*d.H +
    105515910*d.C^2*d.J + 105515910*d.C^2*d.K + 3502299815*d.C^2*d.R - 516147863*d.C^2*d.T +
    3858495960*d.C^2*d.U^2 + 13221709972*d.C^2*d.X - 10334807560*d.C^2*d.Y - 43221960*d.C*d.H*d.U -
    1838715000*d.C*d.J*d.U + 1776445440*d.C*d.K*d.U + 409565340*d.C*d.R*d.U + 4333942294*d.C*d.T*d.U
    + 7354860000*d.C*d.U^3 + 4620983854*d.C*d.U*d.X - 9610145660*d.C*d.U*d.Y + 3078000*d.H^2 -
    87398100*d.H*d.J - 87398100*d.H*d.K - 1556100000*d.H*d.R + 1433414530*d.H*d.T +
    486255600*d.H*d.U^2 - 1954138600*d.H*d.X + 1764372870*d.H*d.Y + 3078000*d.J*d.K -
    778050000*d.J*d.R + 867637850*d.J*d.T + 532236550*d.J*d.X - 778050000*d.J*d.Y -
    778050000*d.K*d.R + 867637850*d.K*d.T + 404248800*d.K*d.U^2 + 532236550*d.K*d.X -
    778050000*d.K*d.Y - 1153661665*d.R*d.T + 10254872400*d.R*d.U^2 - 4658605250*d.R*d.X +
    54696915*d.R*d.Y - 5602137680*d.T*d.U^2 + 5258717685*d.T*d.X + 1714019450*d.T*d.Y -
    8557351360*d.U^2*d.X + 5510998800*d.U^2*d.Y - 1790924135*d.X*d.Y

private theorem certificate (d : Series) :
    1122 * d.residual =
      (-1600101815)*d.XY41 +
      (-4980709305)*d.XY43 +
      (93674750)*d.TR40 +
      (-90795965)*d.XR41 +
      (244605335)*d.TY40 +
      (2023184790)*d.FL40 +
      (1066912605)*d.FL42 +
      (211640*(22930*d.A - 83437*d.C - 22930*d.U))*d.XY31 +
      (-423280*(26765*d.A + 1139*d.C - 26765*d.U))*d.TR30 +
      (25080*(1074461*d.A - 1059384*d.U))*d.XR30 +
      (529100*(1224*d.A - 3343*d.C - 1224*d.U))*d.XR31 +
      (-158241600*d.U)*d.TY31 +
      (1726758*(740*d.A + 2497*d.C - 740*d.U))*d.FL30 := by
  unfold Series.residual Series.XY41 Series.XY43 Series.TR40 Series.XR41 Series.TY40 Series.FL40 Series.FL42 Series.XY31 Series.TR30 Series.XR30 Series.XR31 Series.TY31 Series.FL30
  int_ring

theorem Centred.residual (g : Centred X T Y R H J K u) :
    (series X T Y R H J K u).residual = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1122:Int) ≠ 0 by decide)
  rw [certificate,g.XY41,g.XY43,g.TR40,g.XR41,g.TY40,g.FL40,g.FL42,g.XY31,g.TR30,g.XR30,g.XR31,g.TY31,g.FL30]
  simp

def Series.scaled (d : Series) : Int :=
  -348721318552000*d.A^4 - 709960542277600*d.A^3*d.C + 432296858864000*d.A^3*d.U +
    512997172366800*d.A^2*d.C^2 + 3363890868549600*d.A^2*d.C*d.U + 33239454772000*d.A^2*d.H -
    224269673000*d.A^2*d.J + 302085655000*d.A^2*d.K + 2609752689300*d.A^2*d.R -
    1498106824400*d.A^2*d.T + 221723878048000*d.A^2*d.U^2 - 1740384456100*d.A^2*d.X +
    926698913000*d.A^2*d.Y - 207889731352000*d.A*d.C^3 - 1593256917104000*d.A*d.C^2*d.U +
    6241251024000*d.A*d.C*d.H + 1634145433600*d.A*d.C*d.J - 1610483000800*d.A*d.C*d.K -
    155634829200*d.A*d.C*d.R - 1646898071720*d.A*d.C*d.T - 3715972110272000*d.A*d.C*d.U^2 -
    1755973864520*d.A*d.C*d.X + 3651855350800*d.A*d.C*d.Y - 89949474720000*d.A*d.H*d.U +
    191007912000*d.A*d.J*d.U - 488961960000*d.A*d.K*d.U - 6483186384000*d.A*d.R*d.U +
    2996213648800*d.A*d.T*d.U - 290332026240000*d.A*d.U^3 + 5579494901600*d.A*d.U*d.X -
    3052188576000*d.A*d.U*d.Y - 516059192128000*d.C^4 + 207889731352000*d.C^3*d.U +
    465441616116000*d.C^2*d.H + 40096045800*d.C^2*d.J + 40096045800*d.C^2*d.K +
    1330873929700*d.C^2*d.R - 196136187940*d.C^2*d.T + 557166816624000*d.C^2*d.U^2 +
    5024249789360*d.C^2*d.X - 3927226872800*d.C^2*d.Y - 6241251024000*d.C*d.H*d.U -
    698711700000*d.C*d.J*d.U + 675049267200*d.C*d.K*d.U + 155634829200*d.C*d.R*d.U +
    1646898071720*d.C*d.T*d.U + 1062041784000000*d.C*d.U^3 + 1755973864520*d.C*d.U*d.X -
    3651855350800*d.C*d.U*d.Y + 444463200000*d.H^2 - 33211278000*d.H*d.J - 33211278000*d.H*d.K -
    591318000000*d.H*d.R + 544697521400*d.H*d.T + 70215308640000*d.H*d.U^2 - 742572668000*d.H*d.X +
    670461690600*d.H*d.Y + 3078000*d.J*d.K - 778050000*d.J*d.R + 867637850*d.J*d.T +
    532236550*d.J*d.X - 778050000*d.J*d.Y - 778050000*d.K*d.R + 867637850*d.K*d.T +
    153614544000*d.K*d.U^2 + 532236550*d.K*d.X - 778050000*d.K*d.Y - 1153661665*d.R*d.T +
    3896851512000*d.R*d.U^2 - 4658605250*d.R*d.X + 54696915*d.R*d.Y - 2128812318400*d.T*d.U^2 +
    5258717685*d.T*d.X + 1714019450*d.T*d.Y - 3251793516800*d.U^2*d.X + 2094179544000*d.U^2*d.Y -
    1790924135*d.X*d.Y

structure Quadratic (d : Series) : Prop where
  x2 : 380*d.X = 3600*d.A^2 + 4000*d.C^2 - 190*d.H
  t2 : 380*d.T = 3620*d.A^2 + 3600*d.C^2 - 190*d.H
  y2 : 380*d.Y = 3600*d.A^2 + 3620*d.C^2 - 190*d.H
  r2 : 380*d.R = 3240*d.A^2 + 3600*d.C^2 - 190*d.H
  j2 : 380*d.J = 380*d.A^2 - 760*d.A*d.C - 1520*d.A*d.U + 380*d.C^2 + 1520*d.C*d.U + 323*d.H + 1520*d.U^2
  k2 : 380*d.K = 380*d.A^2 - 760*d.A*d.C + 380*d.C^2 + 323*d.H

theorem Quadratic.pair {d : Series} (q : Quadratic d) (h : d.residual=0) :
    19*d.H = 120*(d.A-d.C)^2 ∨ 19*d.H = 120*(d.A+d.C)^2 := by
  have eq : 380^2 * d.residual =
      (4995*380^2)*((120*(d.A-d.C)^2-19*d.H)*(120*(d.A+d.C)^2-19*d.H)) := by
    calc
      _ = ({d with X := 380*d.X, T := 380*d.T, Y := 380*d.Y, R := 380*d.R, J := 380*d.J, K := 380*d.K}).scaled := by
        simp only [Series.scaled,Series.residual]
        int_ring
      _ = _ := by
        simp only [Series.scaled,q.x2,q.t2,q.y2,q.r2,q.j2,q.k2]
        int_ring
  rw [h,Int.mul_zero] at eq
  have := (Int.mul_eq_zero.mp eq.symm).resolve_left (by decide)
  simp only [Int.mul_eq_zero] at this
  omega

end Queen75.Rect39
