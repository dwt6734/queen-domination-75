import Queen75.Weighted
/-!
# Interpolation equations of orders three and four

The variables x,X are the second and fourth column power sums.
The four row sums are a,A,y,Y and the four common label sums
are c,C,l,L, in increasing order of degree. The odd column sums
are zero. The integer coefficients are checked against the signed
binomial convolution in Unpaired.coeff.
-/
namespace Queen75.ZI
def B3 (x _X a A y _Y c C l _L : Int) : Int :=
  -969*A*a + 1020*A*c + 60*C*c - 323*a^3 + 1020*a^2*c - 1020*a*c^2 + 969*a*x + 320*c^3 - 918*c*x
    - 380*l - 646*y

def B4 (x X a A y Y c C l L : Int) : Int :=
  2907*A^2 - 748*A*C + 5814*A*a^2 - 13464*A*a*c + 7480*A*c^2 - 7106*A*x - 220*C^2 - 748*C*a^2 +
    880*C*a*c + 4180*L + 7106*X + 5814*Y + 969*a^4 - 4488*a^3*c + 7480*a^2*c^2 - 7106*a^2*x -
    5280*a*c^3 + 14960*a*c*x + 4400*a*l + 7752*a*y + 1320*c^4 - 7480*c^2*x - 5280*c*l -
    8976*c*y + 3553*x^2

def B4r (x X a A y Y c C l L : Int) : Int :=
  -10659*A^2 - 21318*A*a^2 + 44880*A*a*c - 22440*A*c^2 + 21318*A*x + 660*C^2 + 2640*C*a*c -
    2640*C*c^2 + 2244*C*x - 12540*L - 17442*X - 21318*Y - 3553*a^4 + 14960*a^3*c -
    22440*a^2*c^2 + 21318*a^2*x + 14080*a*c^3 - 40392*a*c*x - 16720*a*l - 28424*a*y - 3080*c^4
    + 17952*c^2*x + 17600*c*l + 29920*c*y - 8721*x^2

def G4 (x X a A y Y c C l L : Int) : Int :=
  14763*A^2 - 840*A*C + 29526*A*a^2 - 62160*A*a*c + 31920*A*c^2 - 31080*A*x - 456*C^2 - 840*C*a^2
    + 912*C*c^2 - 840*C*x + 16872*L + 29526*X + 29526*Y + 4921*a^4 - 20720*a^3*c +
    31920*a^2*c^2 - 31080*a^2*x - 21280*a*c^3 + 62160*a*c*x + 21280*a*l + 39368*a*y + 5168*c^4
    - 30240*c^2*x - 22496*c*l - 41440*c*y + 14763*x^2

def G4r (x X a A y Y c C l L : Int) : Int :=
  -7770*A^2 - 420*A*C - 15540*A*a^2 + 31080*A*a*c - 15120*A*c^2 + 14763*A*x + 192*C^2 - 420*C*a^2
    + 1680*C*a*c - 1224*C*c^2 + 1134*C*x - 7944*L - 12654*X - 15540*Y - 2590*a^4 + 10360*a^3*c
    - 15120*a^2*c^2 + 14763*a^2*x + 9520*a*c^3 - 27972*a*c*x - 11200*a*l - 20720*a*y - 2176*c^4
    + 12852*c^2*x + 11152*c*l + 20720*c*y - 6327*x^2

end Queen75.ZI

namespace Queen75.Full
open Queen75.ZI
def LocalEq (x X a A y Y c C l L : Int) : Prop :=
  B3 x X a A y Y c C l L = 0 ∧ B4 x X a A y Y c C l L = 0 ∧ B4r x X a A y Y c C l L = 0

def GlobalEq (x X a A y Y c C l L : Int) : Prop :=
  G4 x X a A y Y c C l L = 0 ∧ G4r x X a A y Y c C l L = 0

end Queen75.Full
