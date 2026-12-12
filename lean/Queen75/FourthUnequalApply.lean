import Queen75.FourthUnequalSelect
import Queen75.FourthABCAxis
import Queen75.UnequalABCSound

/-!
# The even-radius unequal branch

The direction with free labels has two multiples of four. The other
direction has two distinct prescribed labels of residue two.
-/
namespace Queen75.FourthLP.Restricted
open Queen75.Large Queen75.Four

private theorem parity_pair {A L u v e f g h : Int}
    (even : A%2=0) (diff : u≠v) (um : u%4=2) (vm : v%4=2)
    (r : Outer.Limited A L u v [e,f] [g,h]) :
    e%4=0 ∧ f%4=0 ∧ g%4=2 ∧ h%4=2 := by
  simp [Outer.Limited,even] at r
  omega

private theorem properties {a : Nat} {m n e f g h : Int} (ha : a ∈ bandEnds)
    (sp : Outer.Restricted (a:Int) m n [e,f] [g,h]) :
    (n.natAbs=a ∨ n.natAbs=a-18) ∧ (m=n ∨ m= -n) ∧ Residues m n e f g h := by
  have ae : (a:Int)%2=0 ∧ 24 ≤ a := by simp [bandEnds] at ha; omega
  unfold Outer.Restricted at sp
  dsimp only at sp
  rcases sp with ⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩|
    ⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩|⟨rfl,rfl,t⟩ <;>
    have := parity_pair ae.1 (by omega) (by omega) (by omega) t <;>
    unfold Residues <;> omega

theorem impossible {qs : List Cell} {i j : Nat} {p q m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (all : ∀ a ∈ bandEnds, Complete a)
    (a : Nat) (ha : a ∈ bandEnds)
    (mx : (Z a).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z a).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (sp : Outer.Restricted (a:Int) m n [e,f] [g,h])
    (tc : ∀ t : Int, t%2=1 → 8 ≤ ((sub (axis (cols qs j)) p).filter (fun z => z%4 == t%4)).length)
    (rc : ∀ t : Int, t%2=1 → 8 ≤ ((sub (axis (rows qs i)) q).filter (fun z => z%4 == t%4)).length) :
    False := by
  obtain ⟨om,eq,res⟩ := properties ha sp
  obtain ⟨lab,imp⟩ := axis_inputs sel ok pi qj ha mx my pd ps eq
  obtain ⟨rt,rr⟩ := ranges sel pi qj ha mx my
  obtain ⟨c,x,y,v,tx,ty,gk⟩ := select ha (all a ha) om eq rt rr
    (Large.all_cover p q sel.otherCovered) pd ps res tc rc imp
  exact exclude sel ok len pi qj ha mx my pd ps sp lab (by omega) c v rt rr tx ty gk

end Queen75.FourthLP.Restricted
