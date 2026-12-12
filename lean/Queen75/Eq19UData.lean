import Queen75.TwoWeighted
import Queen75.IntRing

/-! The two rectangular interpolation tests in the complete
homogeneous (axes) and signed elementary (labels) bases. -/
namespace Queen75.Unequal.Poly
open ZI

structure M where
  r2 : Int
  r3 : Int
  r4 : Int
  u2 : Int
  u3 : Int
  u4 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  y1 : Int
  y2 : Int
  y3 : Int
  y4 : Int
  f1 : Int
  f2 : Int
  f3 : Int
  f4 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  g4 : Int

def data (r u x y f g : List Int) : M :=
  ⟨H r 2, H r 3, H r 4, H u 2, H u 3, H u 4, H x 1, H x 2, H x 3, H x 4, H y 1, H y 2, H y 3, H y 4, E f 1, E f 2, E f 3, E f 4, E g 1, E g 2, E g 3, E g 4⟩

def p19 (a : M) : Int := -70*a.f1 - 70*a.g1 - 140*a.y1

def q19 (a : M) : Int := 70*a.f1 - 70*a.g1 - 140*a.x1

def p28 (a : M) : Int := 70*a.f1*a.y1 + 70*a.f2 - 70*a.g1*a.y1 - 90*a.g2 + 14*a.r2 + 14*a.y2

def p29 (a : M) : Int := -70*a.f1*a.g1 - 70*a.f1*a.y1 - 70*a.g1*a.y1 + 20*a.g2 + 112*a.r2 - 140*a.y2

def q28 (a : M) : Int := -70*a.f1*a.x1 + 70*a.f2 - 70*a.g1*a.x1 - 90*a.g2 + 14*a.u2 + 14*a.x2

def q29 (a : M) : Int := 70*a.f1*a.g1 + 70*a.f1*a.x1 - 70*a.g1*a.x1 + 20*a.g2 + 112*a.u2 - 140*a.x2

def p37 (a : M) : Int := 70*a.f1*a.g1*a.y1 + 45*a.f1*a.g2 - 70*a.f1*a.r2 + 56*a.f1*a.y2 + 35*a.f2*a.g1 - 35*a.f3 - 70*a.g1*a.r2 + 84*a.g1*a.y2 + 20*a.g2*a.y1 - 45*a.g3 - 140*a.r2*a.y1 + 14*a.r3 + 112*a.y3

def p38 (a : M) : Int := -45*a.f1*a.g2 - 56*a.f1*a.r2 + 70*a.f1*a.y2 + 35*a.f2*a.g1 + 70*a.f2*a.y1 + 35*a.f3 + 84*a.g1*a.r2 - 70*a.g1*a.y2 - 90*a.g2*a.y1 - 45*a.g3 + 14*a.r2*a.y1 + 112*a.r3 + 14*a.y3

def p39 (a : M) : Int := -70*a.f1*a.g1*a.y1 - 25*a.f1*a.g2 + 56*a.f1*a.r2 - 70*a.f1*a.y2 - 35*a.f2*a.g1 + 35*a.f3 + 28*a.g1*a.r2 - 70*a.g1*a.y2 + 20*a.g2*a.y1 + 65*a.g3 + 112*a.r2*a.y1 - 28*a.r3 - 140*a.y3

def q37 (a : M) : Int := -70*a.f1*a.g1*a.x1 - 45*a.f1*a.g2 + 70*a.f1*a.u2 - 56*a.f1*a.x2 + 35*a.f2*a.g1 + 35*a.f3 - 70*a.g1*a.u2 + 84*a.g1*a.x2 + 20*a.g2*a.x1 - 45*a.g3 - 140*a.u2*a.x1 + 14*a.u3 + 112*a.x3

def q38 (a : M) : Int := 45*a.f1*a.g2 + 56*a.f1*a.u2 - 70*a.f1*a.x2 + 35*a.f2*a.g1 + 70*a.f2*a.x1 - 35*a.f3 + 84*a.g1*a.u2 - 70*a.g1*a.x2 - 90*a.g2*a.x1 - 45*a.g3 + 14*a.u2*a.x1 + 112*a.u3 + 14*a.x3

def q39 (a : M) : Int := 70*a.f1*a.g1*a.x1 + 25*a.f1*a.g2 - 56*a.f1*a.u2 + 70*a.f1*a.x2 - 35*a.f2*a.g1 - 35*a.f3 + 28*a.g1*a.u2 - 70*a.g1*a.x2 + 20*a.g2*a.x1 + 65*a.g3 + 112*a.u2*a.x1 - 28*a.u3 - 140*a.x3

def p46 (a : M) : Int := -14*a.f1*a.g1*a.y2 + 25*a.f1*a.g2*a.y1 + 45*a.f1*a.g3 + 70*a.f1*a.r2*a.y1 - 70*a.f1*a.r3 - 56*a.f1*a.y3 - 35*a.f2*a.g1*a.y1 - 5*a.f2*a.g2 + 70*a.f2*a.r2 - 56*a.f2*a.y2 - 35*a.f3*a.g1 - 35*a.f3*a.y1 - 5*a.f4 - 70*a.g1*a.r2*a.y1 - 70*a.g1*a.r3 + 28*a.g1*a.y3 - 90*a.g2*a.r2 + 64*a.g2*a.y2 + 65*a.g3*a.y1 + 27*a.g4 + 14*a.r2*a.y2 - 140*a.r3*a.y1 + 14*a.r4 - 28*a.y4

def p47 (a : M) : Int := -70*a.f1*a.g1*a.r2 + 70*a.f1*a.g1*a.y2 + 45*a.f1*a.g2*a.y1 - 70*a.f1*a.r2*a.y1 - 56*a.f1*a.r3 + 56*a.f1*a.y3 + 35*a.f2*a.g1*a.y1 + 40*a.f2*a.g2 - 35*a.f3*a.y1 - 40*a.f4 - 70*a.g1*a.r2*a.y1 + 84*a.g1*a.r3 + 84*a.g1*a.y3 + 20*a.g2*a.r2 + 20*a.g2*a.y2 - 45*a.g3*a.y1 - 72*a.g4 - 140*a.r2*a.y2 + 14*a.r3*a.y1 + 112*a.r4 + 112*a.y4

def p48 (a : M) : Int := 14*a.f1*a.g1*a.r2 - 45*a.f1*a.g2*a.y1 - 45*a.f1*a.g3 - 56*a.f1*a.r2*a.y1 + 56*a.f1*a.r3 + 70*a.f1*a.y3 + 35*a.f2*a.g1*a.y1 - 5*a.f2*a.g2 - 56*a.f2*a.r2 + 70*a.f2*a.y2 + 35*a.f3*a.g1 + 35*a.f3*a.y1 - 5*a.f4 + 84*a.g1*a.r2*a.y1 + 28*a.g1*a.r3 - 70*a.g1*a.y3 + 64*a.g2*a.r2 - 90*a.g2*a.y2 - 45*a.g3*a.y1 + 27*a.g4 + 14*a.r2*a.y2 + 112*a.r3*a.y1 - 28*a.r4 + 14*a.y4

def p49 (a : M) : Int := 42*a.f1*a.g1*a.r2 - 70*a.f1*a.g1*a.y2 - 25*a.f1*a.g2*a.y1 + 20*a.f1*a.g3 + 56*a.f1*a.r2*a.y1 + 28*a.f1*a.r3 - 70*a.f1*a.y3 - 35*a.f2*a.g1*a.y1 - 30*a.f2*a.g2 + 35*a.f3*a.y1 + 30*a.f4 + 28*a.g1*a.r2*a.y1 - 56*a.g1*a.r3 - 70*a.g1*a.y3 - 36*a.g2*a.r2 + 20*a.g2*a.y2 + 65*a.g3*a.y1 + 38*a.g4 + 112*a.r2*a.y2 - 28*a.r3*a.y1 - 56*a.r4 - 140*a.y4

def q46 (a : M) : Int := 14*a.f1*a.g1*a.x2 - 25*a.f1*a.g2*a.x1 - 45*a.f1*a.g3 - 70*a.f1*a.u2*a.x1 + 70*a.f1*a.u3 + 56*a.f1*a.x3 - 35*a.f2*a.g1*a.x1 - 5*a.f2*a.g2 + 70*a.f2*a.u2 - 56*a.f2*a.x2 + 35*a.f3*a.g1 + 35*a.f3*a.x1 - 5*a.f4 - 70*a.g1*a.u2*a.x1 - 70*a.g1*a.u3 + 28*a.g1*a.x3 - 90*a.g2*a.u2 + 64*a.g2*a.x2 + 65*a.g3*a.x1 + 27*a.g4 + 14*a.u2*a.x2 - 140*a.u3*a.x1 + 14*a.u4 - 28*a.x4

def q47 (a : M) : Int := 70*a.f1*a.g1*a.u2 - 70*a.f1*a.g1*a.x2 - 45*a.f1*a.g2*a.x1 + 70*a.f1*a.u2*a.x1 + 56*a.f1*a.u3 - 56*a.f1*a.x3 + 35*a.f2*a.g1*a.x1 + 40*a.f2*a.g2 + 35*a.f3*a.x1 - 40*a.f4 - 70*a.g1*a.u2*a.x1 + 84*a.g1*a.u3 + 84*a.g1*a.x3 + 20*a.g2*a.u2 + 20*a.g2*a.x2 - 45*a.g3*a.x1 - 72*a.g4 - 140*a.u2*a.x2 + 14*a.u3*a.x1 + 112*a.u4 + 112*a.x4

def q48 (a : M) : Int := -14*a.f1*a.g1*a.u2 + 45*a.f1*a.g2*a.x1 + 45*a.f1*a.g3 + 56*a.f1*a.u2*a.x1 - 56*a.f1*a.u3 - 70*a.f1*a.x3 + 35*a.f2*a.g1*a.x1 - 5*a.f2*a.g2 - 56*a.f2*a.u2 + 70*a.f2*a.x2 - 35*a.f3*a.g1 - 35*a.f3*a.x1 - 5*a.f4 + 84*a.g1*a.u2*a.x1 + 28*a.g1*a.u3 - 70*a.g1*a.x3 + 64*a.g2*a.u2 - 90*a.g2*a.x2 - 45*a.g3*a.x1 + 27*a.g4 + 14*a.u2*a.x2 + 112*a.u3*a.x1 - 28*a.u4 + 14*a.x4

def q49 (a : M) : Int := -42*a.f1*a.g1*a.u2 + 70*a.f1*a.g1*a.x2 + 25*a.f1*a.g2*a.x1 - 20*a.f1*a.g3 - 56*a.f1*a.u2*a.x1 - 28*a.f1*a.u3 + 70*a.f1*a.x3 - 35*a.f2*a.g1*a.x1 - 30*a.f2*a.g2 - 35*a.f3*a.x1 + 30*a.f4 + 28*a.g1*a.u2*a.x1 - 56*a.g1*a.u3 - 70*a.g1*a.x3 - 36*a.g2*a.u2 + 20*a.g2*a.x2 + 65*a.g3*a.x1 + 38*a.g4 + 112*a.u2*a.x2 - 28*a.u3*a.x1 - 56*a.u4 - 140*a.x4

structure Eqs (a : M) : Prop where
  hp19 : p19 a = 0
  hq19 : q19 a = 0
  hp28 : p28 a = 0
  hp29 : p29 a = 0
  hq28 : q28 a = 0
  hq29 : q29 a = 0
  hp37 : p37 a = 0
  hp38 : p38 a = 0
  hp39 : p39 a = 0
  hq37 : q37 a = 0
  hq38 : q38 a = 0
  hq39 : q39 a = 0
  hp46 : p46 a = 0
  hp47 : p47 a = 0
  hp48 : p48 a = 0
  hp49 : p49 a = 0
  hq46 : q46 a = 0
  hq47 : q47 a = 0
  hq48 : q48 a = 0
  hq49 : q49 a = 0

end Queen75.Unequal.Poly
