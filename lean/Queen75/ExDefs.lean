import Queen75.Exceptional
import Queen75.WideSymm
import Queen75.FullMoments

namespace Queen75.Imbalance

def Y (qs : List Cell) (b : Int) := (Y0 qs).map (·-b)
def K (qs : List Cell) (a b : Int) := (L qs a).map (·-b)
def Dreal (qs : List Cell) (b : Int) := (D0 qs).map (·-b)
def Dwide (qs : List Cell) (b : Int) := mirror (Dreal qs b)
def red (qs : List Cell) (a b : Int) :=
  (Spacing.colour qs 0).map (Spacing.move (37+a) (37+b))
def blue (qs : List Cell) (a b : Int) :=
  (Spacing.colour qs 1).map (Spacing.move (37+a) (37+b))

structure Common (qs : List Cell) (a b : Int) : Prop where
  first : FirstAxis qs a
  opposite : a%2 ≠ b%2
  sy : Symmetric (Y qs b)
  sk : Symmetric (K qs a b)

structure Shape (qs : List Cell) (a b A F g : Int) : Prop where
  common : Common qs a b
  left : ZI.WideSymm (X qs a) (Y qs b) (K qs a b) A (A-g)
  right : ZI.WideSymm (Dwide qs b) (C qs a) (K qs a b) F (F-g)
  gap : g = 1 ∨ g = 3
  dl : (Dwide qs b).length = 20

end Queen75.Imbalance
