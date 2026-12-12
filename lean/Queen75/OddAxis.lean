import Queen75.OddDual

/-!
# Bounds on the exceptional labels and the two complementary axes
-/
namespace Queen75.OddLP
open Queen75.Large Queen75.Four

private theorem range_of {ts : List Nat} {A i j : Nat} {m p : Int} (ha : A ∈ oddEnds)
    (_ij : i+j=1) (pi : p%2=j)
    (mx : (Z A).Perm (m :: sub (axis (Spacing.linesOf ts i)) p))
    (len : (Spacing.linesOf ts j).length=18 ∨ (Spacing.linesOf ts j).length=19) :
    Range A (sub (axis (Spacing.linesOf ts j)) p) := by
  refine ⟨sub_nd (axis_nd (lines_nodup _ _)) _,?_,?_⟩
  · simpa only [sub,axis,List.length_map] using len
  · intro t ht
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (mem_sub.mp ht)
    have := lines_parity _ _ _ hx
    have := (vacant_mem.mp (List.mem_filter.mp hx).1).1
    have := centre ha mx
    have : A%2=1 := by simp [oddEnds] at ha; omega
    change (x:Int) = t+p at e
    omega

theorem ranges {qs : List Cell} {i j A : Nat} {p q m n : Int} (sel : SelectedGrid qs i j)
    (pi : p%2=j) (qj : q%2=i) (hA : A ∈ oddEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q)) :
    Range A (sub (axis (cols qs j)) p) ∧ Range A (sub (axis (rows qs i)) q) := by
  have ij := sel.opposite
  refine ⟨range_of hA ij pi mx ?_,range_of hA (i:=j) (j:=i) (by omega) qj my ?_⟩
  · change vc qs j=18 ∨ vc qs j=19
    rcases sel.profile with a|a|a <;> omega
  · change vr qs i=18 ∨ vr qs i=19
    rcases sel.profile with a|a|a <;> omega

private theorem improved_axis {ts : List Nat} {A i j : Nat} {m p : Int}
    (ha : A ∈ oddEnds) (_ij : i+j=1) (pi : p%2=j)
    (mx : (Z A).Perm (m :: sub (axis (Spacing.linesOf ts i)) p))
    (hm : m.natAbs=A-18) :
    ∀ z ∈ sub (axis (Spacing.linesOf ts j)) p, z.natAbs ≤ 73-A := by
  have b := improve ha mx hm
  have odd : A%2=1 := by simp [oddEnds] at ha; omega
  intro z hz
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (mem_sub.mp hz)
  have := lines_parity _ _ _ hx
  have := (vacant_mem.mp (List.mem_filter.mp hx).1).1
  change (x:Int) = z+p at e
  omega

theorem special_inputs {qs : List Cell} {i j A : Nat} {p q m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs)
    (pi : p%2=j) (qj : q%2=i) (ha : A ∈ oddEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (_om : n.natAbs=A ∨ n.natAbs=A-18) (eq : m=n ∨ m= -n) :
    (∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A)) ∧
    (n.natAbs=A-18 → ∀ z ∈ sub (axis (cols qs j)) p ++ sub (axis (rows qs i)) q,
      z.natAbs ≤ 73-A) := by
  have lo : 23 ≤ A := by simp [oddEnds] at ha; omega
  refine ⟨?_,?_⟩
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

end Queen75.OddLP
