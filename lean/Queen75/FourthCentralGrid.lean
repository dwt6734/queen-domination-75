import Queen75.FourthMatch

/-!
# The central alternative on the selected board

Every coordinate bound here comes from the board interval [0,74].
The central vacancy fixes the congruence of the two centres, and
the mixed grid supplies the label budget for the matching test.
-/
namespace Queen75.Large
open Queen75.Four Queen75.Imbalance Queen75.ZI

theorem translate_cover {r u d s : List Int} (h : Cover r u d s) (p q : Int) :
    Cover (sub r p) (sub u q) (sub d (q-p)) (sub s (q+p)) := by
  intro x hx y hy
  rcases h _ (mem_sub.mp hx) _ (mem_sub.mp hy) with m|m
  · exact .inl (mem_sub.mpr (by rw [show y-x+(q-p) = y+q-(x+p) by omega]; exact m))
  · exact .inr (mem_sub.mpr (by rw [show y+x+(q+p) = y+q+(x+p) by omega]; exact m))

theorem symmetric_bound {ts : List Nat} {i a : Nat} {p : Int}
    (sy : Symmetric (sub (axis (piece (Spacing.linesOf ts i) a)) p)) :
    ∀ x ∈ sub (axis (piece (Spacing.linesOf ts i) a)) p, -37 ≤ x ∧ x ≤ 37 := by
  have bounds (z : Int) (hz : z ∈ sub (axis (piece (Spacing.linesOf ts i) a)) p) :
      0 ≤ z+p ∧ z+p ≤ 74 := by
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp hz)
    have ub := (vacant_mem.mp (List.mem_filter.mp (List.mem_filter.mp hu).1).1).1
    change (u:Int) = z+p at e
    omega
  intro x hx
  have := bounds x hx
  have := bounds (-x) (sy x hx)
  omega

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.mixed_size (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) :
    (sub (F qs a b) (q-p)).length = 10 ∧ (sub (G qs a b) (q+p)).length = 10 := by
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    (colour_sizes sel).2 (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

theorem mixed_cover (sel : SelectedGrid qs i j) (a b : Nat) (p q : Int) :
    Cover (sub (R qs i a) p) (sub (Y qs j b) q) (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
  translate_cover (axis_cover (piece_cover sel.covered a (b+2))) p q

namespace Central

/-- All four lists of the central alternative are determined up to a
choice of the smallest radius on the long axis. -/
theorem fixed_grid (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q)
    (xp : (sub (X qs i a) p).Perm (sub (D qs a b) (q-p)))
    (yp : (sub (Y qs j b) q).Perm (sub (D qs a b) (q-p)))
    (self : Cover (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p))
      (sub (D qs a b) (q-p)) (sub (D qs a b) (q-p))) :
    (sub (X qs i a) p).Perm labels ∧ (sub (Y qs j b) q).Perm labels ∧
    (sub (D qs a b) (q-p)).Perm labels ∧
    (pos (sub (R qs i a) p) = radii 2 ∨ pos (sub (R qs i a) p) = radii 6) ∧
    Cover (sub (R qs i a) p) labels (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) := by
  have t := h.data
  have zero := residue (mem_sub.mp (xp.symm.subset t.centre))
  have par := h.parity
  have rw : ∀ x ∈ sub (R qs i a) p, x%4 = 2 := by
    intro x hx
    have := residue (mem_sub.mp hx)
    omega
  have rl : ∀ y ∈ sub (D qs a b) (q-p), y%4 = 0 := by
    intro y hy
    have e : (y+(q-p))%4 = ((b:Int)-a)%4 :=
      beq_iff_eq.mp (List.mem_filter.mp (mem_sub.mp hy)).2
    omega
  have nw := sub_nd t.xNodup p
  have sw := t.xSymm
  have lw : (sub (R qs i a) p).length = 10 := by rw [sub,List.length_map,t.xSize]
  have bw : ∀ x ∈ sub (R qs i a) p, x ≤ 37 := fun _ hx => (symmetric_bound sw _ hx).2
  have nl := sub_nd t.dNodup (q-p)
  have ll : (sub (D qs a b) (q-p)).length = 9 := by rw [sub,List.length_map,t.dSize]
  have square := h.complete.major
  have mixed : Cover (sub (R qs i a) p) (sub (D qs a b) (q-p))
      (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
    fun _ hx _ hy => mixed_cover sel a b p q _ hx _ (yp.symm.subset hy)
  have budget : (sub (F qs a b) (q-p)).length + (sub (G qs a b) (q+p)).length ≤ 20 := by
    obtain ⟨u,v⟩ := h.mixed_size sel sp
    omega
  have lp := labels_fixed nw sw lw bw rw nl t.symmetric ll rl t.centre self square mixed budget
  have square' : Cover (sub (R qs i a) p) (sub (R qs i a) p) labels labels :=
    fun _ hx _ hy => (square _ hx _ hy).imp (fun e => lp.subset e) (fun e => lp.subset e)
  have mixed' : Cover (sub (R qs i a) p) labels
      (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) :=
    fun _ hx _ hy => mixed _ hx _ (lp.symm.subset hy)
  exact ⟨xp.trans lp,yp.trans lp,lp,short_axis nw sw lw bw rw square' mixed' budget,mixed'⟩

end Central
end Queen75.Large
