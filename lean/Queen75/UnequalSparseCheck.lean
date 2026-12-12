import Queen75.UnequalSparseData
namespace Queen75.Unequal.Sparse
open Queen75.Even Queen75.ZI
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def even : List Int := [36,-36,34,-34,32,-32,30,-30,28,-28,26,-26,24,-24,
  22,-22,20,-20,18,-18,16,-16,14,-14,12,-12,10,-10,8,-8,6,-6,4,-4,2,-2,0]
def odd : List Int := [37,-37,35,-35,33,-33,31,-31,29,-29,27,-27,25,-25,
  23,-23,21,-21,19,-19,17,-17,15,-15,13,-13,11,-11,9,-9,7,-7,5,-5,3,-3,1,-1]

def domain (h : Int) := if h%2 = 0 then even else odd

def included (h k j l : Int) (xs : List Int) : Bool :=
  xs.sum != h || cube xs != j ||
  sparseList.any fun t =>
    let (a,b,c,d,y) := t
    a == h && b == k && c == j && d == l && y.length == xs.length &&
    xs.all y.contains

def walk (accept : List Int → Bool) : List Int → Nat → Int → Int → List Int → Bool
  | _, 0, k, l, acc => k != 0 || l != 0 || accept acc
  | [], _+1, _, _, _ => true
  | z::zs, n+1, k, l, acc =>
    if k < 0 ∨ l < 0 ∨ (n+1:Int)*(z*z) < k ∨ k*(z*z) < l then true else
    walk accept zs n (k-z*z) (l-z^4) (z::acc) &&
    walk accept zs (n+1) k l acc

def check (q : Int × Int × Int × Int) :=
  let (h,k,j,l) := q
  walk (included h k j l) (domain h) 9 k l []

theorem checked : sparseCases.all check = true := by decide +kernel

end Queen75.Unequal.Sparse
