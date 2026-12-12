import Queen75.DoubleCert
import Queen75.DoubleSupports

namespace Queen75.Double
open Queen75.Radii

def needed (zs ks : List Nat) (m : Nat) : Bool :=
  decide (16 ≤ m) && zs.all (fun z => z%2 != m%2 && decide (z+m ≤ 74)) &&
    decide (9 ≤ (smallC m ks).length) && decide (9 ≤ (bigU m ks).length) &&
    decide (17 ≤ ((signs (bigU m ks)).filter (fun t => (m:Int) - t ≤ 74)).length)

def covered (zs ks : List Nat) (cs : List Cert) : Bool :=
  (List.range 56).all fun m => !needed zs ks m || cs.any fun c =>
    (signs (bigU m ks)).all c.xs.contains && (signs (smallC m ks)).all c.ys.contains

def Checked (zk : List Nat × List Nat) : Prop :=
  ∃ cs : List Cert, cs.all (fun c => c.check zk.1 zk.2) = true ∧ covered zk.1 zk.2 cs = true

end Queen75.Double
