import Queen75.ThirdMData
namespace Queen75.Third.M108
open Queen75.ZI Queen75.Even

def domain : List Int := [-35,-31,-27,-23,-19,-15,-11,-7,-3,1,5,9,13,17,21,25,29,33,37]

def models : List (List Int) := [
  [-35,-31,-27,-23,-19,17,21,25,29,33],
  [-35,-31,-27,-23,-19,21,25,29,33,37],
  [-35,-23,-19,-11,-7,1,5,13,17,29],
  [-31,-27,-23,-19,-15,13,17,21,25,29],
  [-31,-27,-23,-19,-15,17,21,25,29,33],
  [-31,-23,-19,-11,-7,1,5,13,17,25],
  [-31,-19,-11,-7,1,5,13,17,25,37],
  [-27,-23,-19,-15,-11,9,13,17,21,25],
  [-27,-23,-19,-15,-11,13,17,21,25,29],
  [-23,-19,-15,-11,-7,5,9,13,17,21],
  [-23,-19,-15,-11,-7,9,13,17,21,25],
  [-23,-19,-11,-7,1,5,13,17,25,29],
  [-19,-15,-11,-7,-3,1,5,9,13,17],
  [-19,-15,-11,-7,-3,5,9,13,17,21]]

def numer (g h k : Int) := -(9424800*g^4 - 85420*g^2*h + 177*h^2 + 25*k)
def denom (g h : Int) := 3300*g^2 - 15*h

def passes (x : List Int) : Bool :=
  let g := x.sum / 10
  let h := (x.sum^2 + sq x)/2
  let n := numer g h ((x.sum^4 + 6*x.sum^2*sq x + 3*(sq x)^2 + 8*x.sum*cube x + 6*fourth x)/24)
  let d := denom g h
  x.sum%10 != 0 || cube x - 3*g*sq x + 20*g^3 != 0 ||
    n%d != 0 || decide (n/d < 0) || (n/d)%3 == 2 || models.contains x

def walk : List Int → Nat → List Int → Bool
  | _, 0, acc => passes acc
  | [], _+1, _ => true
  | z::zs, n+1, acc =>
    if zs.length < n then true else
    walk zs n (z::acc) && walk zs (n+1) acc

def piece (l : List Int) : Bool := walk (domain.take 14).reverse (10-l.length) l

end Queen75.Third.M108
