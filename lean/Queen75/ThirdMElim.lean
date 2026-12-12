import Queen75.ThirdMData

/-!
# Elimination in degrees one through four

Each step is an integer linear combination of earlier identities with
polynomial multipliers. Two cancellations require the column mean to be
nonzero. The final two identities constrain only the ten columns and
one integral linear combination of label sums.
-/
namespace Queen75.Third.M108
open Queen75.ZI
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option Elab.async false

def bx1 (r : Data) (g : Int) : Int := r.x1 - 10*g

def by1 (r : Data) (g : Int) : Int := r.d1 - 2*g + r.s1 + 2*r.y1

def bt1 (r : Data) (g : Int) : Int := r.d1 + 2*g + r.s1 + 2*r.t1

def by2 (r : Data) (g : Int) : Int := -35*r.d1^2 + 700*r.d1*g - 140*g^2 - 700*g*r.s1 - 35*r.s1^2 - 20*r.s2 - 112*r.x2 + 140*r.y2

def bt2 (r : Data) (g : Int) : Int := -35*r.d1^2 - 700*r.d1*g - 140*g^2 + 700*g*r.s1 - 35*r.s1^2 - 20*r.s2 + 140*r.t2 - 112*r.x2

def bd2 (r : Data) (g : Int) : Int := -315*r.d1^2 + 700*r.d2 - 13860*g^2 + 385*r.s1^2 - 880*r.s2 + 252*r.x2

def bs2 (r : Data) (g : Int) : Int := 1260*r.d1^2 - 3150*r.d1*r.s1 + 223440*g^2 + 1960*r.s1^2 + 20*r.s2 - 1008*r.x2

def bx3 (r : Data) (g : Int) : Int := 440*g^3 - 12*g*r.x2 + r.x3

def by3 (r : Data) (g : Int) : Int := -245*r.d1^3 - 770*r.d1^2*g - 1645*r.d1^2*r.s1 - 42140*r.d1*g^2 + 1540*r.d1*g*r.s1 + 5285*r.d1*r.s1^2 + 224*r.d1*r.x2 - 107800*g^3 - 405300*g^2*r.s1 - 770*g*r.s1^2 + 448*g*r.x2 - 3535*r.s1^3 + 1848*r.s1*r.x2 - 40*r.s3 + 56*r.y3

def bt3 (r : Data) (g : Int) : Int := -245*r.d1^3 + 770*r.d1^2*g - 1645*r.d1^2*r.s1 - 42140*r.d1*g^2 - 1540*r.d1*g*r.s1 + 5285*r.d1*r.s1^2 + 224*r.d1*r.x2 + 107800*g^3 - 405300*g^2*r.s1 + 770*g*r.s1^2 - 448*g*r.x2 - 3535*r.s1^3 + 1848*r.s1*r.x2 - 40*r.s3 + 56*r.t3

def bd3 (r : Data) (g : Int) : Int := 1260*r.d1^3 - 4095*r.d1^2*r.s1 + 226320*r.d1*g^2 + 4320*r.d1*r.s1^2 - 1008*r.d1*r.x2 + 20*r.d3 - 169980*g^2*r.s1 - 1465*r.s1^3 + 756*r.s1*r.x2 - 20*r.s3

def bs3 (r : Data) (g : Int) : Int := -3360*r.d1^3 + 16380*r.d1^2*r.s1 - 577920*r.d1*g^2 - 25200*r.d1*r.s1^2 + 2688*r.d1*r.x2 + 1392720*g^2*r.s1 + 12460*r.s1^3 - 6384*r.s1*r.x2 + 80*r.s3

def bx4 (r : Data) (g : Int) : Int := 52800*r.d1^2*g^2 - 240*r.d1^2*r.x2 - 132000*r.d1*g^2*r.s1 + 600*r.d1*r.s1*r.x2 + 9424800*g^4 + 82500*g^2*r.s1^2 - 85420*g^2*r.x2 - 375*r.s1^2*r.x2 + 177*r.x2^2 + 25*r.x4

theorem eliminate {r : Data} (w : Equations r) {g : Int}
    (h : r.x1 = 10*g) (nz : g ≠ 0) :
    bx3 r g = 0 ∧ bx4 r g = 0 := by
  have hx1 : bx1 r g = 0 := by unfold bx1; omega
  have hy1 : by1 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (70:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (14) * bx1 r g +
          (-1) * p19 r := by
            unfold by1 bx1 p19
            int_ring
      _ = 0 := by rw [hx1,w.ep19]; simp
  have ht1 : bt1 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (70:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-14) * bx1 r g +
          (-1) * q19 r := by
            unfold bt1 bx1 q19
            int_ring
      _ = 0 := by rw [hx1,w.eq19]; simp
  have hy2 : by2 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (1:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-56*r.d1 + 84*r.s1 + 14*r.y1) * bx1 r g +
          (-35*r.d1 + 70*g - 35*r.s1) * by1 r g +
          (-1) * p29 r := by
            unfold by2 bx1 by1 p29
            int_ring
      _ = 0 := by rw [hx1,hy1,w.ep29]; simp
  have ht2 : bt2 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (1:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-1456*r.d1 - 1316*r.s1 - 1400*r.t1 - 1386*r.y1) * bx1 r g +
          (315*r.d1 - 6930*g - 385*r.s1) * by1 r g +
          (-350*r.d1 - 7000*g + 350*r.s1) * bt1 r g +
          (-10) * p28 r +
          (10) * q28 r +
          (-1) * p29 r := by
            unfold bt2 bx1 by1 bt1 p28 q28 p29
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,w.ep28,w.eq28,w.ep29]; simp
  have hd2 : bd2 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (1:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (756*r.d1 + 616*r.s1 + 1386*r.y1) * bx1 r g +
          (-315*r.d1 + 6930*g + 385*r.s1) * by1 r g +
          (10) * p28 r +
          (1) * p29 r := by
            unfold bd2 bx1 by1 p28 p29
            int_ring
      _ = 0 := by rw [hx1,hy1,w.ep28,w.ep29]; simp
  have hs2 : bs2 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left nz
    rw [Int.mul_zero]
    apply Int.eq_of_mul_eq_mul_left (show (18:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-4620*r.d1*r.s1 - 3150*r.d1*r.t1 - 11970*r.d1*r.y1 - 19320*r.d2 - 2450*r.s1*r.t1 + 8330*r.s1*r.y1 + 28680*r.s2 - 5670*r.t2 - 5670*r.y2) * bx1 r g +
          (-59850*r.d1*g - 5075*r.d1*r.s1 - 3500*r.d2 + 41650*g*r.s1 - 9550*r.s2 + 18270*r.x2) * by1 r g +
          (-15750*r.d1*g + 175*r.d1*r.s1 - 1400*r.d2 - 12250*g*r.s1 + 1850*r.s2 - 630*r.x2) * bt1 r g +
          (-45*r.d1 - 405*g - 100*r.s1) * by2 r g +
          (-18*r.d1 - 405*g + 23*r.s1) * bt2 r g +
          (7*r.d1 - 282*g - 7*r.s1) * bd2 r g +
          (775) * p37 r +
          (-5) * q37 r +
          (100) * p38 r +
          (40) * q38 r +
          (630) * p39 r := by
            unfold bs2 bx1 by1 bt1 by2 bt2 bd2 p37 q37 p38 q38 p39
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,w.ep37,w.eq37,w.ep38,w.eq38,w.ep39]; simp
  have hx3 : bx3 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (8820:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (5600*r.d1*r.s1 + 3150*r.d1*r.t1 + 3150*r.d1*r.y1 + 700*r.d2 + 2450*r.s1*r.t1 + 2450*r.s1*r.y1 - 2500*r.s2 + 5670*r.t2 + 5670*r.y2) * bx1 r g +
          (15750*r.d1*g + 175*r.d1*r.s1 - 1400*r.d2 + 12250*g*r.s1 + 1850*r.s2 - 630*r.x2) * by1 r g +
          (15750*r.d1*g - 175*r.d1*r.s1 + 1400*r.d2 + 12250*g*r.s1 - 1850*r.s2 + 630*r.x2) * bt1 r g +
          (-18*r.d1 + 405*g + 23*r.s1) * by2 r g +
          (18*r.d1 + 405*g - 23*r.s1) * bt2 r g +
          (2*g) * bd2 r g +
          (18*g) * bs2 r g +
          (-5) * p37 r +
          (5) * q37 r +
          (40) * p38 r +
          (-40) * q38 r := by
            unfold bx3 bx1 by1 bt1 by2 bt2 bd2 bs2 p37 q37 p38 q38
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,hs2,w.ep37,w.eq37,w.ep38,w.eq38]; simp
  have hy3 : by3 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (315:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-1400*r.d1*r.s1 - 6300*r.d1*r.t1 - 6300*r.d1*r.y1 - 11200*r.d2 - 4900*r.s1*r.t1 + 14700*r.s1*r.y1 + 14800*r.s2 - 11340*r.t2 + 6300*r.y2) * bx1 r g +
          (-31500*r.d1*g - 5250*r.d1*r.s1 - 2100*r.d2 + 73500*g*r.s1 + 1200*r.s2 + 10080*r.x2) * by1 r g +
          (-31500*r.d1*g + 350*r.d1*r.s1 - 2800*r.d2 - 24500*g*r.s1 + 3700*r.s2 - 1260*r.x2) * bt1 r g +
          (-90*r.d1 + 450*g - 60*r.s1) * by2 r g +
          (-36*r.d1 - 810*g + 46*r.s1) * bt2 r g +
          (7*r.d1 - 158*g - 7*r.s1) * bd2 r g +
          (-63*r.d1 - 162*g - 567*r.s1) * bs2 r g +
          (150) * p37 r +
          (-10) * q37 r +
          (60) * p38 r +
          (80) * q38 r := by
            unfold by3 bx1 by1 bt1 by2 bt2 bd2 bs2 p37 q37 p38 q38
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,hs2,w.ep37,w.eq37,w.ep38,w.eq38]; simp
  have ht3 : bt3 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (315:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (1400*r.d1*r.s1 + 6300*r.d1*r.t1 + 6300*r.d1*r.y1 + 11200*r.d2 - 14700*r.s1*r.t1 + 4900*r.s1*r.y1 - 14800*r.s2 - 6300*r.t2 + 11340*r.y2) * bx1 r g +
          (31500*r.d1*g + 350*r.d1*r.s1 - 2800*r.d2 + 24500*g*r.s1 + 3700*r.s2 - 1260*r.x2) * by1 r g +
          (31500*r.d1*g - 5250*r.d1*r.s1 - 2100*r.d2 - 73500*g*r.s1 + 1200*r.s2 + 10080*r.x2) * bt1 r g +
          (-36*r.d1 + 810*g + 46*r.s1) * by2 r g +
          (-90*r.d1 - 450*g - 60*r.s1) * bt2 r g +
          (7*r.d1 + 158*g - 7*r.s1) * bd2 r g +
          (-63*r.d1 + 162*g - 567*r.s1) * bs2 r g +
          (-10) * p37 r +
          (150) * q37 r +
          (80) * p38 r +
          (60) * q38 r := by
            unfold bt3 bx1 by1 bt1 by2 bt2 bd2 bs2 p37 q37 p38 q38
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,hs2,w.ep37,w.eq37,w.ep38,w.eq38]; simp
  have hd3 : bd3 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (315:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-6300*r.d1*r.t1 + 6300*r.d1*r.y1 - 4900*r.s1*r.t1 + 4900*r.s1*r.y1 - 11340*r.t2 + 11340*r.y2) * bx1 r g +
          (31500*r.d1*g + 350*r.d1*r.s1 - 2800*r.d2 + 24500*g*r.s1 + 3700*r.s2 - 1260*r.x2) * by1 r g +
          (-31500*r.d1*g + 350*r.d1*r.s1 - 2800*r.d2 - 24500*g*r.s1 + 3700*r.s2 - 1260*r.x2) * bt1 r g +
          (-36*r.d1 + 810*g + 46*r.s1) * by2 r g +
          (-36*r.d1 - 810*g + 46*r.s1) * bt2 r g +
          (8*r.d1 + r.s1) * bd2 r g +
          (315*r.d1 - 234*r.s1) * bs2 r g +
          (-10) * p37 r +
          (-10) * q37 r +
          (80) * p38 r +
          (80) * q38 r := by
            unfold bd3 bx1 by1 bt1 by2 bt2 bd2 bs2 p37 q37 p38 q38
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,hs2,w.ep37,w.eq37,w.ep38,w.eq38]; simp
  have hs3 : bs3 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left nz
    rw [Int.mul_zero]
    apply Int.eq_of_mul_eq_mul_left (show (70:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-19600*r.d1*r.s1*r.t1 - 19600*r.d1*r.s1*r.y1 - 18900*r.d1*r.s2 - 20580*r.d1*r.t2 - 20580*r.d1*r.y2 - 24500*r.d2*r.s1 - 4900*r.d2*r.t1 - 4900*r.d2*r.y1 + 14700*r.d3 - 18620*r.s1*r.t2 - 18620*r.s1*r.y2 + 700*r.s2*r.t1 + 700*r.s2*r.y1 + 31500*r.s3 - 32340*r.t3 - 32340*r.y3) * bx1 r g +
          (-98000*r.d1*g*r.s1 - 5075*r.d1*r.s2 - 7350*r.d1*r.x2 - 24500*r.d2*g + 3675*r.d2*r.s1 + 6125*r.d3 + 3500*g*r.s2 + 12250*r.s1*r.x2 - 7525*r.s3 + 19110*r.x3) * by1 r g +
          (-98000*r.d1*g*r.s1 + 5075*r.d1*r.s2 + 7350*r.d1*r.x2 - 24500*r.d2*g - 3675*r.d2*r.s1 - 6125*r.d3 + 3500*g*r.s2 - 12250*r.s1*r.x2 + 7525*r.s3 + 19110*r.x3) * bt1 r g +
          (-1470*r.d1*g - 7*r.d1*r.s1 + 112*r.d2 - 1330*g*r.s1 - 138*r.s2 + 42*r.x2) * by2 r g +
          (-1470*r.d1*g + 7*r.d1*r.s1 - 112*r.d2 - 1330*g*r.s1 + 138*r.s2 - 42*r.x2) * bt2 r g +
          (-154*r.d1*g - 35*g*r.s1) * bd2 r g +
          (-10871*r.d1*g - 14210*g*r.s1) * bs2 r g +
          (8820*r.d1 - 10780*r.s1) * bx3 r g +
          (210*r.d1 - 5775*g - 245*r.s1) * by3 r g +
          (-210*r.d1 - 5775*g + 245*r.s1) * bt3 r g +
          (8575*g) * bd3 r g +
          (280) * p46 r +
          (-280) * q46 r +
          (70) * p47 r +
          (-70) * q47 r := by
            unfold bs3 bx1 by1 bt1 by2 bt2 bd2 bs2 bx3 by3 bt3 bd3 p46 q46 p47 q47
            int_ring
      _ = 0 := by rw [hx1,hy1,ht1,hy2,ht2,hd2,hs2,hx3,hy3,ht3,hd3,w.ep46,w.eq46,w.ep47,w.eq47]; simp
  have hx4 : bx4 r g = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show (470400:Int) ≠ 0 by decide)
    rw [Int.mul_zero]
    calc
      _ = (-51352000*r.d1*r.s1*r.y1 - 24367000*r.d1*r.s2 - 52038000*r.d1*r.y2 - 26607000*r.d2*r.s1 - 1862000*r.d2*r.y1 + 28273000*r.d3 - 50666000*r.s1*r.y2 + 2618000*r.s2*r.y1 + 36113000*r.s3 - 94374000*r.y3) * bx1 r g +
          (-256760000*r.d1*g*r.s1 - 13492500*r.d1*r.s2 - 23373000*r.d1*r.x2 - 9310000*r.d2*g + 12372500*r.d2*r.s1 + 15067500*r.d3 + 13090000*g*r.s2 + 27979000*r.s1*r.x2 - 16747500*r.s3 + 46305000*r.x3) * by1 r g +
          (-3717000*r.d1*g - 4900*r.d1*r.s1 + 358400*r.d2 - 3619000*g*r.s1 - 380600*r.s2 + 37800*r.x2) * by2 r g +
          (17920*r.d1^2 - 345100*r.d1*g - 17675*r.d1*r.s1 + 45080*g^2 + 26950*g*r.s1 + 245*r.s1^2 + 8640*r.s2 - 12096*r.x2) * bd2 r g +
          (960855*r.d1^2 - 19767650*r.d1*g - 177275*r.d1*r.s1 + 11531520*g^2 - 16408700*g*r.s1 - 778470*r.s1^2 - 440*r.s2 - 89824*r.x2) * bs2 r g +
          (-441000*r.d1 + 92610000*g - 9653000*r.s1) * bx3 r g +
          (756000*r.d1 - 16852500*g - 780500*r.s1) * by3 r g +
          (-753375*r.d1 + 15643250*g + 618625*r.s1) * bd3 r g +
          (21000*r.d1 - 420000*g - 26250*r.s1) * bs3 r g +
          (336000) * p46 r +
          (-175000) * p47 r +
          (-448000) * p48 r +
          (-252000) * p49 r := by
            unfold bx4 bx1 by1 by2 bd2 bs2 bx3 by3 bd3 bs3 p46 p47 p48 p49
            int_ring
      _ = 0 := by rw [hx1,hy1,hy2,hd2,hs2,hx3,hy3,hd3,hs3,w.ep46,w.ep47,w.ep48,w.ep49]; simp
  exact ⟨hx3,hx4⟩

end Queen75.Third.M108
