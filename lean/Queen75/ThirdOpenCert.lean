import Queen75.ThirdRegCert

/-!
# Odd consecutive columns without a hypothesis on the opposite rows

The two extreme magnitudes of the complementary vacant columns bound
the possible rows. The integer certificates use the same charge
inequalities as the regular case. Zero is included once in the row pool.
-/
namespace Queen75.Third.OpenBand
open Queen75.Radii
open Queen75.Double (universe55)

def evens (M : Nat) := (List.range (M/2+1)).map (fun i : Nat => 2*i)
def axisT (m M : Nat) := signs ((evens M).filter fun t => decide (m ≤ t))
def axisR (a m M : Nat) (e : Int) :=
  universe55.filter (fun r => r%2==0 && decide (r.natAbs ≤ 76-a) &&
    admits a e m r && admits a e M r)

def covers (a : Nat) (cs : List Trial) : Bool :=
  (evens (74-a)).all fun M => (evens M).all fun m =>
    decide (M < m+16) || works cs (axisT m M) (axisR a m M 0) ||
      (alternatives a).all fun e => works cs (axisT m M) (axisR a m M e)

def Checked (a : Nat) : Prop :=
  ∃ cs : List Trial, (∀ c ∈ cs, Reg.check c a = true) ∧ covers a cs = true

end Queen75.Third.OpenBand
