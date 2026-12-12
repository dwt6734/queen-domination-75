import Queen75.FourthLPResult

/-!
# The extreme radii of the complementary vacancy classes

A fixed point can use each exceptional label with only one opposite
point. At most four points are lost. Fourteen remaining even points
force the two extreme radii to differ by at most four.
-/
namespace Queen75.OddLP
open Queen75.Large Queen75.FourthLP

def oddEnds : List Nat := [23,25,27,29,31,33,35,37]

structure Range (a : Nat) (ts : List Int) : Prop where
  nd : ts.Nodup
  len : ts.length=18 ∨ ts.length=19
  bound : ∀ t ∈ ts, t%2=0 ∧ t.natAbs ≤ 75-a

structure Top (ts : List Int) (u : Int) : Prop where
  mem : u ∈ ts
  bound : ∀ t ∈ ts, t.natAbs ≤ u.natAbs

section
variable {a : Nat} {ts rs : List Int} {x y : Int}

private theorem attain (r : Range a ts) : ∃ t, Top ts t := by
  have := r.len
  have ne : ts.map Int.natAbs ≠ [] := by
    intro e
    have m := congrArg List.length e
    rw [List.length_map,List.length_nil] at m
    omega
  cases b : (ts.map Int.natAbs).max? with
  | none => exact (ne (List.max?_eq_none_iff.mp b)).elim
  | some M =>
    obtain ⟨hM,hi⟩ := (List.max?_eq_some_iff Nat.le_refl (by intros; omega)
      (fun _ _ _ => Nat.max_le)).mp b
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hM
    exact ⟨y,hy,fun _ ht => hi _ (List.mem_map_of_mem ht)⟩

private theorem large (r : Range a ts) (u : Top ts x) : 18 ≤ x.natAbs := by
  apply Classical.byContradiction
  intro h
  have sub : ts ⊆ kernelLabels := by
    intro t ht
    have := (r.bound _ ht).1
    have := u.bound _ ht
    simp [kernelLabels]; omega
  have b := size_subset r.nd sub
  have := r.len
  rw [show kernelLabels.length=17 by decide] at b
  omega

private theorem close (rt : Range a ts) (rr : Range a rs) (u : Top ts x) (v : Top rs y)
    (a₁ a₂ a₃ a₄ : Int)
    (small : ∀ r ∈ rs, x.natAbs ≤ r.natAbs+16 ∨ r ∈ [a₁,a₂,a₃,a₄]) :
    x.natAbs ≤ y.natAbs+4 := by
  apply Classical.byContradiction
  intro h
  have px := (rt.bound _ u.mem).1
  have py := (rr.bound _ v.mem).1
  let ws := (List.range 6).map (fun i => y.natAbs-2*i)
  have sub : rs ⊆ Radii.signs ws ++ [a₁,a₂,a₃,a₄] := by
    intro r hr
    rw [List.mem_append]
    rcases small _ hr with s|s
    · have := (rr.bound _ hr).1
      have := v.bound _ hr
      left
      exact Nineteen.signs_abs.mpr (List.mem_map.mpr
        ⟨(y.natAbs-r.natAbs)/2,List.mem_range.mpr (by omega),by omega⟩)
    · exact .inr s
  have b := size_subset rr.nd sub
  have := rr.len
  simp only [ws,List.length_append,Radii.signs,List.length_map,List.length_range,
    List.length_cons,List.length_nil] at b
  omega

theorem tops {d s : List Int} {e f g h : Int} (rt : Range a ts) (rr : Range a rs)
    (cov : ZI.Cover ts rs d s) (pd : d.Perm (kernelLabels ++ [e,f]))
    (ps : s.Perm (kernelLabels ++ [g,h])) :
    ∃ x y : Int, Top ts x ∧ Top rs y ∧ 18 ≤ x.natAbs ∧ 18 ≤ y.natAbs ∧
      x.natAbs ≤ y.natAbs+4 ∧ y.natAbs ≤ x.natAbs+4 := by
  obtain ⟨x,u⟩ := attain rt
  obtain ⟨y,v⟩ := attain rr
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
  refine ⟨x,y,u,v,large rt u,large rr v,?_,?_⟩
  · apply close rt rr u v (e+x) (f+x) (g-x) (h-x)
    intro r hr
    have := outside _ u.mem _ hr
    simp
    omega
  · apply close rr rt v u (y-e) (y-f) (g-y) (h-y)
    intro t ht
    have := outside _ ht _ v.mem
    simp
    omega

end

theorem improve {a i : Nat} {p m : Int} {ts : List Nat} (ha : a ∈ oddEnds)
    (mx : (Z a).Perm (m :: sub (axis (Spacing.linesOf ts i)) p))
    (hm : m.natAbs=a-18) : (a:Int) ≤ p ∧ p ≤ 74-(a:Int) := by
  have both : ∀ a ∈ oddEnds, 23 ≤ a ∧ (a:Int) ∈ Z a ∧ -(a:Int) ∈ Z a := by decide +kernel
  obtain ⟨lo,l,r⟩ := both a ha
  have zero {x : Int} (hx : x ∈ Z a) (ne : x≠m) : 0 ≤ x+p ∧ x+p ≤ 74 := by
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp ((List.mem_cons.mp
      (mx.subset hx)).resolve_left ne))
    have := (vacant_mem.mp (List.mem_filter.mp hu).1).1
    change (u:Int)=x+p at e
    omega
  have := zero l (by omega)
  have := zero r (by omega)
  omega

end Queen75.OddLP
