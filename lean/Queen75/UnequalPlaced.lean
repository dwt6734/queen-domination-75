import Queen75.UnequalBoard
import Queen75.UnequalLabelDefs
import Queen75.Eq19Completion
namespace Queen75.Unequal
open Queen75.Large Queen75.Four

structure Placed (qs : List Cell) (i j : Nat) (p q : Int) (flip : Bool)
    (r u d s : List Int) : Prop where
  pi : p%2=i
  qj : q%2=j
  cols : (r.map (fun x => if flip then -(2*x) else 2*x)).Perm (sub (axis (Four.cols qs i)) p)
  rows : (u.map (fun x => 2*x)).Perm (sub (axis (Four.rows qs j)) q)
  diff : (d.map (fun x => 2*x)).Perm (if flip then sumAll qs p q else diffAll qs p q)
  sum : (s.map (fun x => 2*x)).Perm (if flip then diffAll qs p q else sumAll qs p q)

end Queen75.Unequal
