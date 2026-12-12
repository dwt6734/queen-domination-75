import Queen75.FourthLabels

/-!
# Spread of odd radii

Two fixed columns admit at most eight exceptional rows in all.
A gap of at least 24 between their magnitudes leaves only five
positive odd radii, hence at most ten more signed rows.
-/
namespace Queen75.Large

private theorem extras {l : List Int} (m : kernelLabels ⊆ l) (len : l.length = 19) :
    ∃ a b : Int, ∀ z ∈ l, (-16 ≤ z ∧ z ≤ 16) ∨ z=a ∨ z=b := by
  obtain ⟨u,h⟩ := Even.extraction _ _ (show kernelLabels.Nodup by decide) m
  have n := h.length_eq
  rw [List.length_append,len,show kernelLabels.length = 17 by rfl] at n
  obtain ⟨a,b,rfl⟩ : ∃ a b, u=[a,b] := by
    match u with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp only [List.length_cons,List.length_nil] at n; omega
  have band : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  refine ⟨a,b,?_⟩
  intro z hz
  rcases List.mem_append.mp (h.subset hz) with m|m
  · exact .inl (band _ m)
  · right; simpa using m

private theorem overlap (z y : Int) (oz : z%2=1) (oy : y%2=1)
    (lower : z.natAbs+8 ≤ y.natAbs) (upper : y.natAbs ≤ z.natAbs+16) :
    let a : Int := z.natAbs
    y ∈ [a+8,a+10,a+12,a+14,a+16,-(a+8),-(a+10),-(a+12),-(a+14),-(a+16)] := by
  simp
  omega

theorem spread {xs ys ds ss : List Int} (cov : ZI.Cover xs ys ds ss)
    (ny : ys.Nodup) (ly : ys.length = 19) (py : ∀ y ∈ ys, y%2=1)
    (px : ∀ x ∈ xs, x%2=1) (ld : ds.length = 19) (ls : ss.length = 19)
    (kd : kernelLabels ⊆ ds) (ks : kernelLabels ⊆ ss) :
    ∀ x ∈ xs, ∀ z ∈ xs, x.natAbs ≤ z.natAbs+22 := by
  obtain ⟨a,b,d⟩ := extras kd ld
  obtain ⟨c,e,s⟩ := extras ks ls
  let out := fun x : Int => [a+x,b+x,c-x,e-x]
  have narrow (x : Int) (hx : x ∈ xs) (y : Int) (hy : y ∈ ys) (miss : y ∉ out x) :
      x.natAbs ≤ y.natAbs+16 ∧ y.natAbs ≤ x.natAbs+16 := by
    simp [out] at miss
    rcases cov x hx y hy with h|h
    · have := d _ h
      omega
    · have := s _ h
      omega
  intro x hx z hz
  apply Classical.byContradiction
  intro bad
  have ox := px _ hx
  have oz := px _ hz
  have gap : z.natAbs+24 ≤ x.natAbs := by omega
  let u : Int := z.natAbs
  let common := [u+8,u+10,u+12,u+14,u+16,-(u+8),-(u+10),-(u+12),-(u+14),-(u+16)]
  have sub : ys ⊆ out x ++ out z ++ common := by
    intro y hy
    rw [List.mem_append,List.mem_append]
    by_cases m : y ∈ out x
    · exact .inl (.inl m)
    by_cases n : y ∈ out z
    · exact .inl (.inr n)
    have lo := narrow _ hx _ hy m
    have hi := narrow _ hz _ hy n
    exact .inr (overlap z y oz (py _ hy) (by omega) hi.2)
  have h := size_subset ny sub
  rw [ly,show (out x ++ out z ++ common).length = 18 by rfl] at h
  omega

end Queen75.Large
