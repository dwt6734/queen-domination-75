import Queen75.FourthLPResult

/-! IV.3. Extracting the two spare entries and extending a partial certificate. -/
namespace Queen75.Unequal.Shift
open Queen75.Large

theorem extra {l m : List Int} (hl : l.length=19) (k : kernelLabels ⊆ m) (s : m ⊆ l) :
    ∃ a b : Int, l.Perm (kernelLabels ++ [a,b]) ∧
      m.filter (fun z => !kernelLabels.contains z) ⊆ [a,b] := by
  obtain ⟨u,h⟩ := Even.extraction _ _ (show kernelLabels.Nodup by decide) (List.Subset.trans k s)
  have n := h.length_eq
  rw [List.length_append,hl,show kernelLabels.length=17 by rfl] at n
  match u with
  | [a,b] =>
    refine ⟨a,b,h,?_⟩
    intro z hz
    obtain ⟨m,ne⟩ := List.mem_filter.mp hz
    rcases List.mem_append.mp (h.subset (s m)) with t|t
    · rw [List.contains_iff_mem.mpr t] at ne
      contradiction
    · exact t
  | [] | [_] | _::_::_::_ => simp only [List.length_nil,List.length_cons] at n; omega

private theorem abc {L u v : Int} {d s D S : List Int}
    (a : d ⊆ D) (b : s ⊆ S) (h : Outer.ABC L u v d s) : Outer.ABC L u v D S := by
  rcases h with ⟨x,y⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact .inl ⟨b x,b y⟩
  · exact .inr (.inl ⟨a x,a y,b z⟩)
  · exact .inr (.inr ⟨a x,a y,b z⟩)

theorem promote {a x y : Int} {d s D S : List Int} (h : Outer.Special a x y d s)
    (h1 : d ⊆ D) (h2 : s ⊆ S) : Outer.Special a x y D S := by
  rcases h with h|h|h|h|h|h|h|h
  · left; exact ⟨h.1,h.2.1,abc h1 h2 h.2.2⟩
  · right; left; exact ⟨h.1,h.2.1,abc h1 h2 h.2.2⟩
  · right; right; left; exact ⟨h.1,h.2.1,abc h1 h2 h.2.2⟩
  · right; right; right; left; exact ⟨h.1,h.2.1,abc h1 h2 h.2.2⟩
  · right; right; right; right; left; exact ⟨h.1,h.2.1,abc h2 h1 h.2.2⟩
  · right; right; right; right; right; left; exact ⟨h.1,h.2.1,abc h2 h1 h.2.2⟩
  · right; right; right; right; right; right; left; exact ⟨h.1,h.2.1,abc h2 h1 h.2.2⟩
  · right; right; right; right; right; right; right; exact ⟨h.1,h.2.1,abc h2 h1 h.2.2⟩

end Queen75.Unequal.Shift
