import Queen75.FourthABCGeo
import Queen75.FourthABCResidues

/-!
# Bounds on the exceptional labels and the two complementary axes
-/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four

private theorem improved_axis {ts : List Nat} {A i j : Nat} {m p : Int}
    (ha : A ∈ bandEnds) (ij : i+j=1) (pi : p%2=i)
    (mx : (Z A).Perm (m :: sub (axis (Spacing.linesOf ts i)) p))
    (hm : m.natAbs=A-18) :
    ∀ z ∈ sub (axis (Spacing.linesOf ts j)) p, z.natAbs ≤ 73-A := by
  have b := improve ha mx hm
  have even : A%2=0 := by simp [bandEnds] at ha; omega
  intro z hz
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (mem_sub.mp hz)
  have := lines_parity _ _ _ hx
  have := (vacant_mem.mp (List.mem_filter.mp hx).1).1
  change (x:Int) = z+p at e
  omega

theorem axis_inputs {qs : List Cell} {i j A : Nat} {p q m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs)
    (pi : p%2=i) (qj : q%2=j) (ha : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (eq : m=n ∨ m= -n) :
    (∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A)) ∧
    (n.natAbs=A-18 → ∀ z ∈ sub (axis (cols qs j)) p ++ sub (axis (rows qs i)) q,
      z.natAbs ≤ 73-A) := by
  constructor
  · have tx := centre ha mx
    have ty := centre ha my
    have ld (z : Int) (hz : z ∈ diffAll qs p q) : z.natAbs ≤ 2*(76-A) := by
      obtain ⟨c,hc,u⟩ := List.mem_map.mp (mem_sub.mp hz)
      obtain ⟨u₁,u₂⟩ := ok.2 _ (List.mem_filter.mp hc).1
      change (c.2:Int)-c.1=z+(q-p) at u
      omega
    have ls (z : Int) (hz : z ∈ sumAll qs p q) : z.natAbs ≤ 2*(76-A) := by
      obtain ⟨c,hc,u⟩ := List.mem_map.mp (mem_sub.mp hz)
      obtain ⟨u₁,u₂⟩ := ok.2 _ (List.mem_filter.mp hc).1
      change (c.2:Int)+c.1=z+(q+p) at u
      omega
    intro z hz
    have mem : z ∈ [e,f] ∨ z ∈ [g,h] := List.mem_append.mp (show z ∈ [e,f] ++ [g,h] from hz)
    rcases mem with d|s
    · exact ld _ (pd.symm.subset (List.mem_append.mpr (.inr d)))
    · exact ls _ (ps.symm.subset (List.mem_append.mpr (.inr s)))
  · intro hn z hz
    have ij := sel.opposite
    rcases List.mem_append.mp hz with u|u
    · exact improved_axis ha ij pi mx (by omega) z u
    · exact improved_axis ha (i:=j) (j:=i) (by omega) qj my hn z u

theorem special_inputs {qs : List Cell} {i j A : Nat} {p q m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs)
    (pi : p%2=i) (qj : q%2=j) (ha : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (sp : Outer.Special A m n [e,f] [g,h])
    (res : e%4=2 ∧ f%4=2 ∧ g%4=2 ∧ h%4=2) :
    (n.natAbs=A ∨ n.natAbs=A-18) ∧ (m=n ∨ m= -n) ∧
    (∀ z ∈ [e,f,g,h], z%4=2 ∧ z.natAbs ≤ 2*(76-A)) ∧
    (n.natAbs=A-18 → ∀ z ∈ sub (axis (cols qs j)) p ++ sub (axis (rows qs i)) q,
      z.natAbs ≤ 73-A) := by
  have lo : 24 ≤ A := by simp [bandEnds] at ha; omega
  have om : (n.natAbs=A ∨ n.natAbs=A-18) ∧ (m=n ∨ m= -n) := by
    unfold Outer.Special at sp
    omega
  obtain ⟨labs,imp⟩ := axis_inputs sel ok pi qj ha mx my pd ps om.2
  exact ⟨om.1,om.2,fun z hz => ⟨by simp at hz; omega,labs _ hz⟩,imp⟩

end Queen75.FourthLP
