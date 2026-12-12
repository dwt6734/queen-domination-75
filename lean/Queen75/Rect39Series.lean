import Queen75.Rect39Branches

/-!
# The aligned coordinates

The row origin is the common mean of R and H. Orient columns
so that K.sum = T.sum + Y.sum. In this orientation the sums
of X, R and H are zero, and C = -Y.sum.
-/
namespace Queen75.Rect39
open Queen75.ZI
open Queen75.Even (sq)

structure Series where
  A : Int
  C : Int
  U : Int
  X : Int
  T : Int
  Y : Int
  R : Int
  H : Int
  J : Int
  K : Int
  t : Int
  y : Int
  r : Int
  h : Int
  j : Int
  k : Int
  x4 : Int
  t4 : Int
  y4 : Int
  r4 : Int
  h4 : Int
  j4 : Int
  k4 : Int

def series (X T Y R H J K : List Int) (u : Int) : Series :=
  ⟨T.sum,-Y.sum,u,sq X,sq T,sq Y,sq R,sq H,sq J,sq K,
   cube T,cube Y,cube R,cube H,cube J,cube K,fourth X,fourth T,fourth Y,fourth R,
   fourth H,fourth J,fourth K⟩

structure Centred (X T Y R H J K : List Int) (u : Int) : Prop extends Grid X T Y R H J K where
  r0 : R.sum = 0
  h0 : H.sum = 0
  js : J.sum = T.sum + Y.sum - 2*u
  ks : K.sum = T.sum + Y.sum
  nz : u ≠ 0
  vne : T.sum + Y.sum - u ≠ 0

end Queen75.Rect39

