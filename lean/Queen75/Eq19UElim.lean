import Queen75.Eq19UData

/-! Triangular elimination through degree four. Each identity below
is verified by an explicit integral combination of previous equations. -/
namespace Queen75.Unequal.Poly

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def zx1 (a : M) : Int := -a.f1 + a.g1 + 2*a.x1

def zy1 (a : M) : Int := a.f1 + a.g1 + 2*a.y1

def zu2 (a : M) : Int := -a.r2 + a.u2

def zx2 (a : M) : Int := -35*a.f1^2 - 35*a.g1^2 - 20*a.g2 - 112*a.r2 + 140*a.x2

def zy2 (a : M) : Int := -35*a.f1^2 - 35*a.g1^2 - 20*a.g2 - 112*a.r2 + 140*a.y2

def zf2 (a : M) : Int := -315*a.f1^2 + 700*a.f2 + 385*a.g1^2 - 880*a.g2 + 252*a.r2

def zr3 (a : M) : Int := a.r3

def zu3 (a : M) : Int := a.u3

def zx3 (a : M) : Int := -245*a.f1^3 + 385*a.f1^2*a.g1 - 245*a.f1*a.g1^2 - 140*a.f1*a.g2 - 784*a.f1*a.r2 + 385*a.g1^3 + 220*a.g1*a.g2 + 672*a.g1*a.r2 + 1960*a.x3

def zy3 (a : M) : Int := 245*a.f1^3 + 385*a.f1^2*a.g1 + 245*a.f1*a.g1^2 + 140*a.f1*a.g2 + 784*a.f1*a.r2 + 385*a.g1^3 + 220*a.g1*a.g2 + 672*a.g1*a.r2 + 1960*a.y3

def zf3 (a : M) : Int := a.f1*a.g1^2 - a.f1*a.g2 + a.f3

def zg3 (a : M) : Int := 315*a.f1^2*a.g1 + 315*a.g1^3 - 520*a.g1*a.g2 - 252*a.g1*a.r2 + 700*a.g3

def zr4 (a : M) : Int := -44100*a.f1^4 + 315000*a.f1^3*a.g1 - 500325*a.f1^2*a.g1^2 - 71400*a.f1^2*a.g2 + 70560*a.f1^2*a.r2 + 315000*a.f1*a.g1^3 + 180000*a.f1*a.g1*a.g2 - 252000*a.f1*a.g1*a.r2 - 119350*a.g1^4 - 114400*a.g1^2*a.g2 + 130760*a.g1^2*a.r2 + 1100*a.g2^2 + 169120*a.g2*a.r2 - 910224*a.r2^2 + 1470000*a.r4

def zu4 (a : M) : Int := -44100*a.f1^4 + 262500*a.f1^3*a.g1 - 500325*a.f1^2*a.g1^2 - 71400*a.f1^2*a.g2 + 70560*a.f1^2*a.r2 + 262500*a.f1*a.g1^3 + 150000*a.f1*a.g1*a.g2 - 210000*a.f1*a.g1*a.r2 - 119350*a.g1^4 - 114400*a.g1^2*a.g2 + 130760*a.g1^2*a.r2 + 1100*a.g2^2 + 169120*a.g2*a.r2 - 910224*a.r2^2 + 1470000*a.u4

def zx4 (a : M) : Int := -99225*a.f1^4 + 630000*a.f1^3*a.g1 - 680575*a.f1^2*a.g1^2 - 64400*a.f1^2*a.g2 - 282240*a.f1^2*a.r2 + 630000*a.f1*a.g1^3 + 360000*a.f1*a.g1*a.g2 - 504000*a.f1*a.g1*a.r2 - 244475*a.g1^4 - 147400*a.g1^2*a.g2 - 166040*a.g1^2*a.r2 + 23100*a.g2^2 - 88480*a.g2*a.r2 - 592704*a.r2^2 + 1470000*a.x4

def zy4 (a : M) : Int := -99225*a.f1^4 - 680575*a.f1^2*a.g1^2 - 64400*a.f1^2*a.g2 - 282240*a.f1^2*a.r2 - 244475*a.g1^4 - 147400*a.g1^2*a.g2 - 166040*a.g1^2*a.r2 + 23100*a.g2^2 - 88480*a.g2*a.r2 - 592704*a.r2^2 + 1470000*a.y4

def zL (a : M) : Int := -35*a.f1^3*a.g1 - 35*a.f1*a.g1^3 - 20*a.f1*a.g1*a.g2 + 28*a.f1*a.g1*a.r2

theorem hzx1 {a : M} (h : Eqs a) : zx1 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (70:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-1)*q19 a := by
          unfold zx1 q19
          int_ring
    _ = 0 := by
      rw [h.hq19]
      simp

theorem hzy1 {a : M} (h : Eqs a) : zy1 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (70:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-1)*p19 a := by
          unfold zy1 p19
          int_ring
    _ = 0 := by
      rw [h.hp19]
      simp

theorem hzu2 {a : M} (h : Eqs a) : zu2 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (252:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-10)*p28 a +
        (-1)*p29 a +
        (10)*q28 a +
        (1)*q29 a +
        (315*a.f1 - 385*a.g1)*zy1 a +
        (315*a.f1 + 385*a.g1)*zx1 a := by
          unfold zu2 p28 p29 q28 q29 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp28, h.hp29, h.hq28, h.hq29, hzy1 h, hzx1 h]
      simp

theorem hzx2 {a : M} (h : Eqs a) : zx2 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (9:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-40)*p28 a +
        (-4)*p29 a +
        (40)*q28 a +
        (-5)*q29 a +
        (1260*a.f1 - 1540*a.g1)*zy1 a +
        (1575*a.f1 + 1225*a.g1)*zx1 a := by
          unfold zx2 p28 p29 q28 q29 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp28, h.hp29, h.hq28, h.hq29, hzy1 h, hzx1 h]
      simp

theorem hzy2 {a : M} (h : Eqs a) : zy2 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-1)*p29 a +
        (-35*a.f1 - 35*a.g1)*zy1 a := by
          unfold zy2 p29 zy1
          int_ring
    _ = 0 := by
      rw [h.hp29, hzy1 h]
      simp

theorem hzf2 {a : M} (h : Eqs a) : zf2 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (10)*p28 a +
        (1)*p29 a +
        (-315*a.f1 + 385*a.g1)*zy1 a := by
          unfold zf2 p28 p29 zy1
          int_ring
    _ = 0 := by
      rw [h.hp28, h.hp29, hzy1 h]
      simp

theorem hzr3 {a : M} (h : Eqs a) : zr3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1260:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (110)*p37 a +
        (20)*p38 a +
        (90)*p39 a +
        (-2*a.g1 - 2*a.y1)*zf2 a +
        (-9*a.f1 - 11*a.g1)*zy2 a +
        (-315*a.f1^2 - 700*a.f1*a.g1 + 385*a.g1^2 - 1980*a.g2 + 2772*a.r2)*zy1 a := by
          unfold zr3 p37 p38 p39 zf2 zy2 zy1
          int_ring
    _ = 0 := by
      rw [h.hp37, h.hp38, h.hp39, hzf2 h, hzy2 h, hzy1 h]
      simp

theorem hzu3 {a : M} (h : Eqs a) : zu3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1260:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (110)*q37 a +
        (20)*q38 a +
        (90)*q39 a +
        (-2*a.g1 - 2*a.x1)*zf2 a +
        (9*a.f1 - 11*a.g1)*zx2 a +
        (-3780*a.f1 + 3500*a.g1 + 5040*a.x1)*zu2 a +
        (-315*a.f1^2 + 700*a.f1*a.g1 + 385*a.g1^2 - 1980*a.g2 + 2772*a.r2)*zx1 a := by
          unfold zu3 q37 q38 q39 zf2 zx2 zu2 zx1
          int_ring
    _ = 0 := by
      rw [h.hq37, h.hq38, h.hq39, hzf2 h, hzx2 h, hzu2 h, hzx1 h]
      simp

theorem hzx3 {a : M} (h : Eqs a) : zx3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (9:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (1560)*p37 a +
        (120)*p38 a +
        (1260)*p39 a +
        (160)*q37 a +
        (-20)*q38 a +
        (-28*a.g1 + 2*a.x1 - 12*a.y1)*zf2 a +
        (-54*a.f1 - 246*a.g1)*zy2 a +
        (54*a.f1 - 106*a.g1)*zx2 a +
        (-10080*a.f1 + 12880*a.g1 + 22680*a.x1)*zu2 a +
        (-1890*a.f1^2 - 10500*a.f1*a.g1 + 2310*a.g1^2 - 28080*a.g2 + 39312*a.r2)*zy1 a +
        (315*a.f1^2 + 5600*a.f1*a.g1 - 385*a.g1^2 - 1620*a.g2 + 11088*a.r2)*zx1 a := by
          unfold zx3 p37 p38 p39 q37 q38 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp37, h.hp38, h.hp39, h.hq37, h.hq38, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzy3 {a : M} (h : Eqs a) : zy3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (9:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (160)*p37 a +
        (-20)*p38 a +
        (1560)*q37 a +
        (120)*q38 a +
        (1260)*q39 a +
        (-28*a.g1 - 12*a.x1 + 2*a.y1)*zf2 a +
        (-54*a.f1 - 106*a.g1)*zy2 a +
        (54*a.f1 - 246*a.g1)*zx2 a +
        (-45360*a.f1 + 63840*a.g1 + 75600*a.x1)*zu2 a +
        (315*a.f1^2 - 5600*a.f1*a.g1 - 385*a.g1^2 - 1620*a.g2 + 11088*a.r2)*zy1 a +
        (-1890*a.f1^2 + 10500*a.f1*a.g1 + 2310*a.g1^2 - 28080*a.g2 + 39312*a.r2)*zx1 a := by
          unfold zy3 p37 p38 q37 q38 q39 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp37, h.hp38, h.hq37, h.hq38, h.hq39, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzf3 {a : M} (h : Eqs a) : zf3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (2100:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-260)*p37 a +
        (-20)*p38 a +
        (-210)*p39 a +
        (260)*q37 a +
        (20)*q38 a +
        (210)*q39 a +
        (-2*a.x1 + 2*a.y1)*zf2 a +
        (9*a.f1 + 41*a.g1)*zy2 a +
        (9*a.f1 - 41*a.g1)*zx2 a +
        (-7560*a.f1 + 10640*a.g1 + 12600*a.x1)*zu2 a +
        (315*a.f1^2 + 1750*a.f1*a.g1 - 385*a.g1^2 + 4680*a.g2 - 6552*a.r2)*zy1 a +
        (-315*a.f1^2 + 1750*a.f1*a.g1 + 385*a.g1^2 - 4680*a.g2 + 6552*a.r2)*zx1 a := by
          unfold zf3 p37 p38 p39 q37 q38 q39 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp37, h.hp38, h.hp39, h.hq37, h.hq38, h.hq39, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzg3 {a : M} (h : Eqs a) : zg3 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (3:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (260)*p37 a +
        (20)*p38 a +
        (210)*p39 a +
        (260)*q37 a +
        (20)*q38 a +
        (210)*q39 a +
        (-7*a.g1 - 2*a.x1 - 2*a.y1)*zf2 a +
        (-9*a.f1 - 41*a.g1)*zy2 a +
        (9*a.f1 - 41*a.g1)*zx2 a +
        (-7560*a.f1 + 10640*a.g1 + 12600*a.x1)*zu2 a +
        (-315*a.f1^2 - 1750*a.f1*a.g1 + 385*a.g1^2 - 4680*a.g2 + 6552*a.r2)*zy1 a +
        (-315*a.f1^2 + 1750*a.f1*a.g1 + 385*a.g1^2 - 4680*a.g2 + 6552*a.r2)*zx1 a := by
          unfold zg3 p37 p38 p39 q37 q38 q39 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp37, h.hp38, h.hp39, h.hq37, h.hq38, h.hq39, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzr4 {a : M} (h : Eqs a) : zr4 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (4:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (168000)*p46 a +
        (-87500)*p47 a +
        (-224000)*p48 a +
        (-126000)*p49 a +
        (-21600*a.f1 - 23925*a.y1)*zg3 a +
        (13720000*a.g1 + 15067500*a.y1)*zf3 a +
        (10800*a.f1 - 11150*a.g1)*zy3 a +
        (22932000*a.f1 + 18326000*a.g1 + 46305000*a.y1)*zr3 a +
        (17675*a.g1*a.y1 - 800*a.g2 - 34720*a.r2 + 35840*a.y2)*zf2 a +
        (80640*a.f1^2 - 2450*a.f1*a.g1 - 98560*a.g1^2 + 34980*a.g2 - 45612*a.r2)*zy2 a +
        (6552000*a.f1^2*a.g1 - 7533750*a.f1*a.g1^2 + 787500*a.f1*a.g2 - 11686500*a.f1*a.r2 + 365750*a.g1^3 + 1556500*a.g1*a.g2 + 8747900*a.g1*a.r2)*zy1 a := by
          unfold zr4 p46 p47 p48 p49 zg3 zf3 zy3 zr3 zf2 zy2 zy1
          int_ring
    _ = 0 := by
      rw [h.hp46, h.hp47, h.hp48, h.hp49, hzg3 h, hzf3 h, hzy3 h, hzr3 h, hzf2 h, hzy2 h, hzy1 h]
      simp

theorem hzu4 {a : M} (h : Eqs a) : zu4 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (4:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (28000)*p46 a +
        (-122500)*p47 a +
        (-224000)*p48 a +
        (-126000)*p49 a +
        (140000)*q46 a +
        (35000)*q47 a +
        (-3600*a.f1 - 10750*a.x1 - 13175*a.y1)*zg3 a +
        (3920000*a.g1 - 6125000*a.x1 + 8942500*a.y1)*zf3 a +
        (7800*a.f1 - 7650*a.g1)*zy3 a +
        (-3000*a.f1 - 3500*a.g1)*zx3 a +
        (-11760000*a.f1 + 6860000*a.g1 + 19110000*a.x1)*zu3 a +
        (11172000*a.f1 + 11466000*a.g1 + 27195000*a.y1)*zr3 a +
        (5250*a.g1*a.x1 + 12425*a.g1*a.y1 - 800*a.g2 - 20720*a.r2 - 14000*a.u2 + 11200*a.x2 + 24640*a.y2)*zf2 a +
        (55440*a.f1^2 + 1050*a.f1*a.g1 - 67760*a.g1^2 + 33580*a.g2 - 46452*a.r2)*zy2 a +
        (25200*a.f1^2 + 3500*a.f1*a.g1 - 30800*a.g1^2 + 1400*a.g2 - 20160*a.r2 + 21000*a.u2)*zx2 a +
        (-3675000*a.f1^2 - 2450000*a.f1*a.g1 + 7350000*a.f1*a.x1 + 6125000*a.g1^2 + 12250000*a.g1*a.x1 + 5880000*a.r2)*zu2 a +
        (4032000*a.f1^2*a.g1 - 4471250*a.f1*a.g1^2 + 262500*a.f1*a.g2 - 8011500*a.f1*a.r2 - 316750*a.g1^3 + 2041500*a.g1*a.g2 + 4638900*a.g1*a.r2)*zy1 a +
        (2520000*a.f1^2*a.g1 + 3062500*a.f1*a.g1^2 - 525000*a.f1*a.g2 + 3675000*a.f1*a.r2 + 682500*a.g1^3 - 485000*a.g1*a.g2 + 4109000*a.g1*a.r2)*zx1 a := by
          unfold zu4 p46 p47 p48 p49 q46 q47 zg3 zf3 zy3 zx3 zu3 zr3 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp46, h.hp47, h.hp48, h.hp49, h.hq46, h.hq47, hzg3 h, hzf3 h, hzy3 h, hzx3 h, hzu3 h, hzr3 h, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzx4 {a : M} (h : Eqs a) : zx4 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (4:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (168000)*p46 a +
        (-105000)*p47 a +
        (-84000)*p48 a +
        (-126000)*p49 a +
        (-140000)*q46 a +
        (17500)*q47 a +
        (-21600*a.f1 + 14125*a.x1 - 16050*a.y1)*zg3 a +
        (13720000*a.g1 + 4287500*a.x1 + 9555000*a.y1)*zf3 a +
        (6300*a.f1 - 5400*a.g1)*zy3 a +
        (4500*a.f1 + 1250*a.g1)*zx3 a +
        (8820000*a.f1 - 11270000*a.g1 - 19845000*a.x1)*zu3 a +
        (14112000*a.f1 + 15876000*a.g1 + 30870000*a.y1)*zr3 a +
        (-7875*a.g1*a.x1 + 11550*a.g1*a.y1 - 800*a.g2 - 23520*a.r2 + 14000*a.u2 - 11200*a.x2 + 21840*a.y2)*zf2 a +
        (49140*a.f1^2 + 6300*a.f1*a.g1 - 60060*a.g1^2 + 39480*a.g2 - 51912*a.r2)*zy2 a +
        (-25200*a.f1^2 + 22750*a.f1*a.g1 + 30800*a.g1^2 - 8900*a.g2 + 20160*a.r2 + 31500*a.u2)*zx2 a +
        (5512500*a.f1^2 - 1225000*a.f1*a.g1 - 11025000*a.f1*a.x1 - 4287500*a.g1^2 - 8575000*a.g1*a.x1)*zu2 a +
        (4347000*a.f1^2*a.g1 - 4777500*a.f1*a.g1^2 + 1575000*a.f1*a.g2 - 8379000*a.f1*a.r2 + 304500*a.g1^3 + 909000*a.g1*a.g2 + 4019400*a.g1*a.r2)*zy1 a +
        (-3465000*a.f1^2*a.g1 - 2143750*a.f1*a.g1^2 + 787500*a.f1*a.g2 - 5512500*a.f1*a.r2 - 708750*a.g1^3 + 207500*a.g1*a.g2 - 1515500*a.g1*a.r2)*zx1 a := by
          unfold zx4 p46 p47 p48 p49 q46 q47 zg3 zf3 zy3 zx3 zu3 zr3 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp46, h.hp47, h.hp48, h.hp49, h.hq46, h.hq47, hzg3 h, hzf3 h, hzy3 h, hzx3 h, hzu3 h, hzr3 h, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

theorem hzy4 {a : M} (h : Eqs a) : zy4 a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (4:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (28000)*p46 a +
        (-87500)*p47 a +
        (-84000)*p48 a +
        (-126000)*p49 a +
        (-3600*a.f1 - 1925*a.y1)*zg3 a +
        (3920000*a.g1 + 5267500*a.y1)*zf3 a +
        (1800*a.f1 - 4150*a.g1)*zy3 a +
        (5292000*a.f1 + 4606000*a.g1 + 11025000*a.y1)*zr3 a +
        (3675*a.g1*a.y1 - 800*a.g2 - 9520*a.r2 + 10640*a.y2)*zf2 a +
        (23940*a.f1^2 - 16450*a.f1*a.g1 - 29260*a.g1^2 + 30580*a.g2 - 252*a.r2)*zy2 a +
        (882000*a.f1^2*a.g1 - 2633750*a.f1*a.g1^2 + 787500*a.f1*a.g2 - 2866500*a.f1*a.r2 - 404250*a.g1^3 + 1116500*a.g1*a.g2 + 2503900*a.g1*a.r2)*zy1 a := by
          unfold zy4 p46 p47 p48 p49 zg3 zf3 zy3 zr3 zf2 zy2 zy1
          int_ring
    _ = 0 := by
      rw [h.hp46, h.hp47, h.hp48, h.hp49, hzg3 h, hzf3 h, hzy3 h, hzr3 h, hzf2 h, hzy2 h, hzy1 h]
      simp

theorem hzL {a : M} (h : Eqs a) : zL a = 0 := by
  apply Int.eq_of_mul_eq_mul_left (show (1200:Int) ≠ 0 by decide)
  rw [Int.mul_zero]
  calc
    _ = (-28000)*p46 a +
        (-3500)*p47 a +
        (-28000)*p48 a +
        (28000)*q46 a +
        (3500)*q47 a +
        (28000)*q48 a +
        (-575*a.x1 + 575*a.y1)*zg3 a +
        (-122500*a.x1 - 122500*a.y1)*zf3 a +
        (300*a.f1 - 450*a.g1)*zy3 a +
        (300*a.f1 + 450*a.g1)*zx3 a +
        (-588000*a.f1 + 882000*a.g1 + 735000*a.x1)*zu3 a +
        (-588000*a.f1 - 882000*a.g1 - 735000*a.y1)*zr3 a +
        (-175*a.g1*a.x1 + 175*a.g1*a.y1 + 560*a.r2 - 560*a.u2 - 560*a.x2 + 560*a.y2)*zf2 a +
        (1260*a.f1^2 - 1050*a.f1*a.g1 - 1540*a.g1^2 - 1180*a.g2 + 1092*a.r2)*zy2 a +
        (-1260*a.f1^2 - 1050*a.f1*a.g1 + 1540*a.g1^2 + 1180*a.g2 + 1008*a.r2 - 2100*a.u2)*zx2 a +
        (-249900*a.f1^2 + 147000*a.f1*a.g1 + 147000*a.f1*a.x1 + 142100*a.g1^2 - 147000*a.g1*a.x1 + 123200*a.g2 - 94080*a.r2)*zu2 a +
        (-63000*a.f1^2*a.g1 + 61250*a.f1*a.g1^2 - 262500*a.f1*a.g2 + 73500*a.f1*a.r2 - 124250*a.g1^3 + 226500*a.g1*a.g2 + 123900*a.g1*a.r2)*zy1 a +
        (63000*a.f1^2*a.g1 + 61250*a.f1*a.g1^2 - 262500*a.f1*a.g2 + 73500*a.f1*a.r2 + 124250*a.g1^3 - 226500*a.g1*a.g2 - 123900*a.g1*a.r2)*zx1 a := by
          unfold zL p46 p47 p48 q46 q47 q48 zg3 zf3 zy3 zx3 zu3 zr3 zf2 zy2 zx2 zu2 zy1 zx1
          int_ring
    _ = 0 := by
      rw [h.hp46, h.hp47, h.hp48, h.hq46, h.hq47, h.hq48, hzg3 h, hzf3 h, hzy3 h, hzx3 h, hzu3 h, hzr3 h, hzf2 h, hzy2 h, hzx2 h, hzu2 h, hzy1 h, hzx1 h]
      simp

end Queen75.Unequal.Poly
