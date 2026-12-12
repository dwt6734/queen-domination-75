import Queen75.TwoWeighted
import Queen75.IntRing

/-! # Two 10 by 9 grids with the same ten differences and eight sums

We keep complete homogeneous functions on each axis and signed
elementary functions on both label lists. The first axis of the second
grid is the negative of the first axis of the first grid.
-/
namespace Queen75.Third.M108
open Queen75.ZI Queen75.Unpaired
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

structure Data where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  y1 : Int
  y2 : Int
  y3 : Int
  y4 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  t4 : Int
  d1 : Int
  d2 : Int
  d3 : Int
  d4 : Int
  s1 : Int
  s2 : Int
  s3 : Int
  s4 : Int

def p19 (r : Data) : Int := -70*r.d1 - 70*r.s1 + 14*r.x1 - 140*r.y1
def q19 (r : Data) : Int := -70*r.d1 - 70*r.s1 - 140*r.t1 - 14*r.x1
def p28 (r : Data) : Int := -70*r.d1*r.x1 + 70*r.d1*r.y1 + 70*r.d2 - 70*r.s1*r.x1 - 70*r.s1*r.y1 - 90*r.s2 - 140*r.x1*r.y1 + 14*r.x2 + 14*r.y2
def q28 (r : Data) : Int := 70*r.d1*r.t1 + 70*r.d1*r.x1 + 70*r.d2 - 70*r.s1*r.t1 + 70*r.s1*r.x1 - 90*r.s2 + 140*r.t1*r.x1 + 14*r.t2 + 14*r.x2
def p29 (r : Data) : Int := -70*r.d1*r.s1 - 56*r.d1*r.x1 - 70*r.d1*r.y1 + 84*r.s1*r.x1 - 70*r.s1*r.y1 + 20*r.s2 + 14*r.x1*r.y1 + 112*r.x2 - 140*r.y2
def q29 (r : Data) : Int := -70*r.d1*r.s1 - 70*r.d1*r.t1 + 56*r.d1*r.x1 - 70*r.s1*r.t1 - 84*r.s1*r.x1 + 20*r.s2 - 14*r.t1*r.x1 - 140*r.t2 + 112*r.x2
def p37 (r : Data) : Int := 70*r.d1*r.s1*r.y1 + 45*r.d1*r.s2 + 70*r.d1*r.x1*r.y1 - 70*r.d1*r.x2 + 56*r.d1*r.y2 + 35*r.d2*r.s1 + 70*r.d2*r.x1 - 35*r.d3 - 70*r.s1*r.x1*r.y1 - 70*r.s1*r.x2 + 84*r.s1*r.y2 - 90*r.s2*r.x1 + 20*r.s2*r.y1 - 45*r.s3 + 14*r.x1*r.y2 - 140*r.x2*r.y1 + 14*r.x3 + 112*r.y3
def q37 (r : Data) : Int := 70*r.d1*r.s1*r.t1 + 45*r.d1*r.s2 - 70*r.d1*r.t1*r.x1 + 56*r.d1*r.t2 - 70*r.d1*r.x2 + 35*r.d2*r.s1 - 70*r.d2*r.x1 - 35*r.d3 + 70*r.s1*r.t1*r.x1 + 84*r.s1*r.t2 - 70*r.s1*r.x2 + 20*r.s2*r.t1 + 90*r.s2*r.x1 - 45*r.s3 - 140*r.t1*r.x2 - 14*r.t2*r.x1 + 112*r.t3 - 14*r.x3
def p38 (r : Data) : Int := -70*r.d1*r.s1*r.x1 - 45*r.d1*r.s2 - 70*r.d1*r.x1*r.y1 - 56*r.d1*r.x2 + 70*r.d1*r.y2 + 35*r.d2*r.s1 + 70*r.d2*r.y1 + 35*r.d3 - 70*r.s1*r.x1*r.y1 + 84*r.s1*r.x2 - 70*r.s1*r.y2 + 20*r.s2*r.x1 - 90*r.s2*r.y1 - 45*r.s3 - 140*r.x1*r.y2 + 14*r.x2*r.y1 + 112*r.x3 + 14*r.y3
def q38 (r : Data) : Int := 70*r.d1*r.s1*r.x1 - 45*r.d1*r.s2 + 70*r.d1*r.t1*r.x1 + 70*r.d1*r.t2 - 56*r.d1*r.x2 + 35*r.d2*r.s1 + 70*r.d2*r.t1 + 35*r.d3 + 70*r.s1*r.t1*r.x1 - 70*r.s1*r.t2 + 84*r.s1*r.x2 - 90*r.s2*r.t1 - 20*r.s2*r.x1 - 45*r.s3 + 14*r.t1*r.x2 + 140*r.t2*r.x1 + 14*r.t3 - 112*r.x3
def p39 (r : Data) : Int := 14*r.d1*r.s1*r.x1 - 70*r.d1*r.s1*r.y1 - 25*r.d1*r.s2 - 56*r.d1*r.x1*r.y1 + 56*r.d1*r.x2 - 70*r.d1*r.y2 - 35*r.d2*r.s1 - 56*r.d2*r.x1 + 35*r.d3 + 84*r.s1*r.x1*r.y1 + 28*r.s1*r.x2 - 70*r.s1*r.y2 + 64*r.s2*r.x1 + 20*r.s2*r.y1 + 65*r.s3 + 14*r.x1*r.y2 + 112*r.x2*r.y1 - 28*r.x3 - 140*r.y3
def q39 (r : Data) : Int := -70*r.d1*r.s1*r.t1 - 14*r.d1*r.s1*r.x1 - 25*r.d1*r.s2 + 56*r.d1*r.t1*r.x1 - 70*r.d1*r.t2 + 56*r.d1*r.x2 - 35*r.d2*r.s1 + 56*r.d2*r.x1 + 35*r.d3 - 84*r.s1*r.t1*r.x1 - 70*r.s1*r.t2 + 28*r.s1*r.x2 + 20*r.s2*r.t1 - 64*r.s2*r.x1 + 65*r.s3 + 112*r.t1*r.x2 - 14*r.t2*r.x1 - 140*r.t3 + 28*r.x3
def p46 (r : Data) : Int := 70*r.d1*r.s1*r.x1*r.y1 - 14*r.d1*r.s1*r.y2 + 45*r.d1*r.s2*r.x1 + 25*r.d1*r.s2*r.y1 + 45*r.d1*r.s3 + 56*r.d1*r.x1*r.y2 + 70*r.d1*r.x2*r.y1 - 70*r.d1*r.x3 - 56*r.d1*r.y3 + 35*r.d2*r.s1*r.x1 - 35*r.d2*r.s1*r.y1 - 5*r.d2*r.s2 + 70*r.d2*r.x2 - 56*r.d2*r.y2 - 35*r.d3*r.s1 - 35*r.d3*r.x1 - 35*r.d3*r.y1 - 5*r.d4 + 84*r.s1*r.x1*r.y2 - 70*r.s1*r.x2*r.y1 - 70*r.s1*r.x3 + 28*r.s1*r.y3 + 20*r.s2*r.x1*r.y1 - 90*r.s2*r.x2 + 64*r.s2*r.y2 - 45*r.s3*r.x1 + 65*r.s3*r.y1 + 27*r.s4 + 112*r.x1*r.y3 + 14*r.x2*r.y2 - 140*r.x3*r.y1 + 14*r.x4 - 28*r.y4
def q46 (r : Data) : Int := -70*r.d1*r.s1*r.t1*r.x1 - 14*r.d1*r.s1*r.t2 + 25*r.d1*r.s2*r.t1 - 45*r.d1*r.s2*r.x1 + 45*r.d1*r.s3 + 70*r.d1*r.t1*r.x2 - 56*r.d1*r.t2*r.x1 - 56*r.d1*r.t3 + 70*r.d1*r.x3 - 35*r.d2*r.s1*r.t1 - 35*r.d2*r.s1*r.x1 - 5*r.d2*r.s2 - 56*r.d2*r.t2 + 70*r.d2*r.x2 - 35*r.d3*r.s1 - 35*r.d3*r.t1 + 35*r.d3*r.x1 - 5*r.d4 - 70*r.s1*r.t1*r.x2 - 84*r.s1*r.t2*r.x1 + 28*r.s1*r.t3 + 70*r.s1*r.x3 - 20*r.s2*r.t1*r.x1 + 64*r.s2*r.t2 - 90*r.s2*r.x2 + 65*r.s3*r.t1 + 45*r.s3*r.x1 + 27*r.s4 + 140*r.t1*r.x3 + 14*r.t2*r.x2 - 112*r.t3*r.x1 - 28*r.t4 + 14*r.x4
def p47 (r : Data) : Int := -70*r.d1*r.s1*r.x2 + 70*r.d1*r.s1*r.y2 - 45*r.d1*r.s2*r.x1 + 45*r.d1*r.s2*r.y1 + 70*r.d1*r.x1*r.y2 - 70*r.d1*r.x2*r.y1 - 56*r.d1*r.x3 + 56*r.d1*r.y3 + 35*r.d2*r.s1*r.x1 + 35*r.d2*r.s1*r.y1 + 40*r.d2*r.s2 + 70*r.d2*r.x1*r.y1 + 35*r.d3*r.x1 - 35*r.d3*r.y1 - 40*r.d4 - 70*r.s1*r.x1*r.y2 - 70*r.s1*r.x2*r.y1 + 84*r.s1*r.x3 + 84*r.s1*r.y3 - 90*r.s2*r.x1*r.y1 + 20*r.s2*r.x2 + 20*r.s2*r.y2 - 45*r.s3*r.x1 - 45*r.s3*r.y1 - 72*r.s4 + 14*r.x1*r.y3 - 140*r.x2*r.y2 + 14*r.x3*r.y1 + 112*r.x4 + 112*r.y4
def q47 (r : Data) : Int := 70*r.d1*r.s1*r.t2 - 70*r.d1*r.s1*r.x2 + 45*r.d1*r.s2*r.t1 + 45*r.d1*r.s2*r.x1 - 70*r.d1*r.t1*r.x2 - 70*r.d1*r.t2*r.x1 + 56*r.d1*r.t3 + 56*r.d1*r.x3 + 35*r.d2*r.s1*r.t1 - 35*r.d2*r.s1*r.x1 + 40*r.d2*r.s2 - 70*r.d2*r.t1*r.x1 - 35*r.d3*r.t1 - 35*r.d3*r.x1 - 40*r.d4 - 70*r.s1*r.t1*r.x2 + 70*r.s1*r.t2*r.x1 + 84*r.s1*r.t3 - 84*r.s1*r.x3 + 90*r.s2*r.t1*r.x1 + 20*r.s2*r.t2 + 20*r.s2*r.x2 - 45*r.s3*r.t1 + 45*r.s3*r.x1 - 72*r.s4 - 14*r.t1*r.x3 - 140*r.t2*r.x2 - 14*r.t3*r.x1 + 112*r.t4 + 112*r.x4
def p48 (r : Data) : Int := -70*r.d1*r.s1*r.x1*r.y1 + 14*r.d1*r.s1*r.x2 - 25*r.d1*r.s2*r.x1 - 45*r.d1*r.s2*r.y1 - 45*r.d1*r.s3 - 70*r.d1*r.x1*r.y2 - 56*r.d1*r.x2*r.y1 + 56*r.d1*r.x3 + 70*r.d1*r.y3 - 35*r.d2*r.s1*r.x1 + 35*r.d2*r.s1*r.y1 - 5*r.d2*r.s2 - 56*r.d2*r.x2 + 70*r.d2*r.y2 + 35*r.d3*r.s1 + 35*r.d3*r.x1 + 35*r.d3*r.y1 - 5*r.d4 - 70*r.s1*r.x1*r.y2 + 84*r.s1*r.x2*r.y1 + 28*r.s1*r.x3 - 70*r.s1*r.y3 + 20*r.s2*r.x1*r.y1 + 64*r.s2*r.x2 - 90*r.s2*r.y2 + 65*r.s3*r.x1 - 45*r.s3*r.y1 + 27*r.s4 - 140*r.x1*r.y3 + 14*r.x2*r.y2 + 112*r.x3*r.y1 - 28*r.x4 + 14*r.y4
def q48 (r : Data) : Int := 70*r.d1*r.s1*r.t1*r.x1 + 14*r.d1*r.s1*r.x2 - 45*r.d1*r.s2*r.t1 + 25*r.d1*r.s2*r.x1 - 45*r.d1*r.s3 - 56*r.d1*r.t1*r.x2 + 70*r.d1*r.t2*r.x1 + 70*r.d1*r.t3 - 56*r.d1*r.x3 + 35*r.d2*r.s1*r.t1 + 35*r.d2*r.s1*r.x1 - 5*r.d2*r.s2 + 70*r.d2*r.t2 - 56*r.d2*r.x2 + 35*r.d3*r.s1 + 35*r.d3*r.t1 - 35*r.d3*r.x1 - 5*r.d4 + 84*r.s1*r.t1*r.x2 + 70*r.s1*r.t2*r.x1 - 70*r.s1*r.t3 - 28*r.s1*r.x3 - 20*r.s2*r.t1*r.x1 - 90*r.s2*r.t2 + 64*r.s2*r.x2 - 45*r.s3*r.t1 - 65*r.s3*r.x1 + 27*r.s4 - 112*r.t1*r.x3 + 14*r.t2*r.x2 + 140*r.t3*r.x1 + 14*r.t4 - 28*r.x4
def p49 (r : Data) : Int := 14*r.d1*r.s1*r.x1*r.y1 + 42*r.d1*r.s1*r.x2 - 70*r.d1*r.s1*r.y2 + 39*r.d1*r.s2*r.x1 - 25*r.d1*r.s2*r.y1 + 20*r.d1*r.s3 - 56*r.d1*r.x1*r.y2 + 56*r.d1*r.x2*r.y1 + 28*r.d1*r.x3 - 70*r.d1*r.y3 - 21*r.d2*r.s1*r.x1 - 35*r.d2*r.s1*r.y1 - 30*r.d2*r.s2 - 56*r.d2*r.x1*r.y1 - 21*r.d3*r.x1 + 35*r.d3*r.y1 + 30*r.d4 + 84*r.s1*r.x1*r.y2 + 28*r.s1*r.x2*r.y1 - 56*r.s1*r.x3 - 70*r.s1*r.y3 + 64*r.s2*r.x1*r.y1 - 36*r.s2*r.x2 + 20*r.s2*r.y2 - r.s3*r.x1 + 65*r.s3*r.y1 + 38*r.s4 + 14*r.x1*r.y3 + 112*r.x2*r.y2 - 28*r.x3*r.y1 - 56*r.x4 - 140*r.y4
def q49 (r : Data) : Int := -14*r.d1*r.s1*r.t1*r.x1 - 70*r.d1*r.s1*r.t2 + 42*r.d1*r.s1*r.x2 - 25*r.d1*r.s2*r.t1 - 39*r.d1*r.s2*r.x1 + 20*r.d1*r.s3 + 56*r.d1*r.t1*r.x2 + 56*r.d1*r.t2*r.x1 - 70*r.d1*r.t3 - 28*r.d1*r.x3 - 35*r.d2*r.s1*r.t1 + 21*r.d2*r.s1*r.x1 - 30*r.d2*r.s2 + 56*r.d2*r.t1*r.x1 + 35*r.d3*r.t1 + 21*r.d3*r.x1 + 30*r.d4 + 28*r.s1*r.t1*r.x2 - 84*r.s1*r.t2*r.x1 - 70*r.s1*r.t3 + 56*r.s1*r.x3 - 64*r.s2*r.t1*r.x1 + 20*r.s2*r.t2 - 36*r.s2*r.x2 + 65*r.s3*r.t1 + r.s3*r.x1 + 38*r.s4 + 28*r.t1*r.x3 + 112*r.t2*r.x2 - 14*r.t3*r.x1 - 140*r.t4 - 56*r.x4

structure Equations (r : Data) : Prop where
  ep19 : p19 r = 0
  eq19 : q19 r = 0
  ep28 : p28 r = 0
  eq28 : q28 r = 0
  ep29 : p29 r = 0
  eq29 : q29 r = 0
  ep37 : p37 r = 0
  eq37 : q37 r = 0
  ep38 : p38 r = 0
  eq38 : q38 r = 0
  ep39 : p39 r = 0
  eq39 : q39 r = 0
  ep46 : p46 r = 0
  eq46 : q46 r = 0
  ep47 : p47 r = 0
  eq47 : q47 r = 0
  ep48 : p48 r = 0
  eq48 : q48 r = 0
  ep49 : p49 r = 0
  eq49 : q49 r = 0

def data (x y t d s : List Int) : Data :=
  ⟨H x 1, H x 2, H x 3, H x 4, H y 1, H y 2, H y 3, H y 4, H t 1, H t 2, H t 3, H t 4, E d 1, E d 2, E d 3, E d 4, E s 1, E s 2, E s 3, E s 4⟩

theorem negH (x : List Int) (m : Nat) :
    H (x.map Neg.neg) m = (-1:Int)^m * H x m := by
  induction m generalizing x with
  | zero => simp [H_zero]
  | succ m ih =>
    induction x with
    | nil => simp [H]
    | cons x xs step =>
      rw [List.map_cons,H,H,step,
        show H (-x :: xs.map Neg.neg) m = (-1:Int)^m * H (x::xs) m from ih (x::xs),Int.pow_succ]
      int_ring

end Queen75.Third.M108
