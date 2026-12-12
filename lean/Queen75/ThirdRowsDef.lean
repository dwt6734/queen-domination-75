import Queen75.Third

namespace Queen75.Third

def rowPart (A g : Int) :=
  [A-g,A-3*g,A-5*g,A-7*g,A-9*g,A-11*g,A-13*g,A-15*g,A-17*g]

def fullRows (A g : Int) := rowPart A g ++ (rowPart A g).map Neg.neg

def smallLabels (g : Int) := [0,4*g,8*g,12*g,16*g,-(4*g),-(8*g),-(12*g),-(16*g)]

end Queen75.Third
