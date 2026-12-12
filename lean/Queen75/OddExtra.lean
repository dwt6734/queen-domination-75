import Queen75.OddGeo

/-!
# Equality at the extreme radii

If one radius exceeds the other by four, the shorter axis has both
signs of its extreme value. Losing either sign leaves at most thirteen
positions beyond the four exceptional incidences.
-/
namespace Queen75.OddLP
open Queen75.Large Queen75.FourthLP

private theorem both_short {a : Nat} {rs : List Int} {x y : Int}
    (rr : Range a rs) (v : Top rs y) (a₁ a₂ a₃ a₄ : Int)
    (small : ∀ r ∈ rs, x.natAbs ≤ r.natAbs+16 ∨ r ∈ [a₁,a₂,a₃,a₄])
    (gap : x.natAbs=y.natAbs+4) : Top rs (-y) := by
  refine ⟨?_, fun r hr => by simpa using v.bound r hr⟩
  apply Classical.byContradiction
  intro h
  have py := (rr.bound _ v.mem).1
  let ws := (List.range 6).map (fun i => y.natAbs-(2*i+2))
  have sub : rs ⊆ y :: (Radii.signs ws ++ [a₁,a₂,a₃,a₄]) := by
    intro r hr
    rw [List.mem_cons,List.mem_append]
    by_cases eq : r=y
    · exact .inl eq
    have opp : r≠-y := by rintro rfl; exact h hr
    rcases small _ hr with s|s
    · have := (rr.bound _ hr).1
      have := v.bound _ hr
      right; left
      exact Nineteen.signs_abs.mpr (List.mem_map.mpr
        ⟨(y.natAbs-r.natAbs-2)/2,List.mem_range.mpr (by omega),by omega⟩)
    · exact .inr (.inr s)
  have b := size_subset rr.nd sub
  have := rr.len
  simp only [ws,List.length_append,Radii.signs,List.length_map,List.length_range,
    List.length_cons,List.length_nil] at b
  omega

theorem both {a : Nat} {ts rs d s : List Int} {x y e f g h : Int}
    (rt : Range a ts) (rr : Range a rs) (tx : Top ts x) (ty : Top rs y)
    (cov : ZI.Cover ts rs d s) (pd : d.Perm (kernelLabels ++ [e,f]))
    (ps : s.Perm (kernelLabels ++ [g,h])) :
    (x.natAbs=y.natAbs+4 → Top rs (-y)) ∧ (y.natAbs=x.natAbs+4 → Top ts (-x)) := by
  have band : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  have outside (t : Int) (ht : t ∈ ts) (r : Int) (hr : r ∈ rs) :
      (t.natAbs ≤ r.natAbs+16 ∧ r.natAbs ≤ t.natAbs+16) ∨
      r-t=e ∨ r-t=f ∨ r+t=g ∨ r+t=h := by
    rcases cov t ht r hr with d|s
    · rcases List.mem_append.mp (pd.subset d) with m|m
      · have := band _ m
        omega
      · simp at m; omega
    · rcases List.mem_append.mp (ps.subset s) with m|m
      · have := band _ m
        omega
      · simp at m; omega
  constructor
  · apply both_short rr ty (e+x) (f+x) (g-x) (h-x)
    intro r hr
    have := outside _ tx.mem _ hr
    simp
    omega
  · apply both_short rt tx (y-e) (y-f) (g-y) (h-y)
    intro t ht
    have := outside _ ht _ ty.mem
    simp
    omega

end Queen75.OddLP
