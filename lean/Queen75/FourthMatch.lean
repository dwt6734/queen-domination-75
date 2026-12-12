import Queen75.FourthCenter

/-!
# Three matching certificates for the central case

If the smallest positive radius is 10, 14, or 18, there are 21 entries
of the mixed rectangle with pairwise distinct differences and pairwise
distinct sums. Only 20 labels are available.
-/
namespace Queen75.Large.Central
open Queen75.ZI Queen75.Imbalance

def diff (a : Int × Int) := a.2-a.1
def add (a : Int × Int) := a.2+a.1

theorem match_bound {es : List (Int × Int)} {f g : List Int}
    (nd : (es.map diff).Nodup) (ns : (es.map add).Nodup)
    (hit : ∀ e ∈ es, diff e ∈ f ∨ add e ∈ g) : es.length ≤ f.length+g.length := by
  induction es generalizing f g with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at nd ns
    rw [List.length_cons]
    rcases hit _ List.mem_cons_self with h|h
    · have m := ih (f := f.erase (diff e)) (g := g) nd.2 ns.2 (by
        intro a ha
        have ne : diff a ≠ diff e := fun he => nd.1 (List.mem_map.mpr ⟨a,ha,he⟩)
        rw [List.mem_erase_of_ne ne]
        exact hit a (List.mem_cons_of_mem _ ha))
      rw [List.length_erase_of_mem h] at m
      have := List.length_pos_of_mem h
      omega
    · have m := ih (f := f) (g := g.erase (add e)) nd.2 ns.2 (by
        intro a ha
        have ne : add a ≠ add e := fun he => ns.1 (List.mem_map.mpr ⟨a,ha,he⟩)
        rw [List.mem_erase_of_ne ne]
        exact hit a (List.mem_cons_of_mem _ ha))
      rw [List.length_erase_of_mem h] at m
      have := List.length_pos_of_mem h
      omega

private def witness (t : Int) : List (Int × Int) :=
  if t=10 then
    [(-22,16),(10,-12),(-10,12),(-10,16),(26,-16),(26,-12),(26,-8),
     (26,-4),(26,0),(18,12),(-22,8),(-26,8),(26,8),(-26,16),(-14,-8),
     (26,12),(26,16),(-22,-4),(-14,-16),(-18,-16),(-26,-12)]
  else if t=14 then
    [(-14,12),(-14,16),(18,-12),(18,-8),(30,-16),(30,-12),(30,-8),
     (30,-4),(26,4),(26,8),(-22,-4),(-14,-16),(22,16),(-30,8),(-26,8),
     (-30,16),(-26,16),(-14,8),(30,16),(26,16),(-18,-16)]
  else
    [(18,-16),(18,-12),(18,-8),(30,-16),(34,-16),(30,-8),(34,-8),
     (26,4),(18,16),(22,16),(26,16),(30,16),(34,16),(-18,-16),
     (-26,-4),(-34,8),(-30,8),(-34,16),(-30,16),(-18,8),(-18,12)]

private theorem witness_ok {t : Int} (h : t=10 ∨ t=14 ∨ t=18) :
    (witness t).length = 21 ∧ ((witness t).map diff).Nodup ∧
      ((witness t).map add).Nodup ∧
      (witness t).all (fun e => ((radii t).contains e.1 || (radii t).contains (-e.1)) &&
        labels.contains e.2) = true := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem short_axis {w f g : List Int} (nw : w.Nodup) (sw : Symmetric w)
    (lw : w.length = 10) (bw : ∀ x ∈ w, x ≤ 37) (rw : ∀ x ∈ w, x%4 = 2)
    (square : Cover w w labels labels) (mixed : Cover w labels f g)
    (budget : f.length+g.length ≤ 20) :
    pos w = radii 2 ∨ pos w = radii 6 := by
  obtain ⟨t,m,e⟩ := consecutive nw sw lw bw rw square
  simp at m
  rcases m with rfl|rfl|h
  · exact .inl e
  · exact .inr e
  obtain ⟨len,nd,ns,ok⟩ := witness_ok h
  have bound := match_bound (f := f) (g := g) nd ns (by
    intro a ha
    have hx := List.all_eq_true.mp ok a ha
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff,← e] at hx
    refine mixed a.1 ?_ a.2 hx.2
    rcases hx.1 with m|m
    · exact (mem_pos.mp m).1
    · simpa using sw _ (mem_pos.mp m).1)
  omega

end Queen75.Large.Central
