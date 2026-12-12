import Queen75.ThirdMWalk
import Queen75.ThirdMTable
import Queen75.ThirdLooseThree
import Queen75.ThirdOpenEnd
import Queen75.ThirdEvenEnd
import Queen75.ThirdRegEnd

/-!
# Closing both 20 by 19 profiles

The unequal case uses four orders of interpolation followed by a
check on one ten-element set, up to sign. No list of queen placements
or choices of the nine rows is used in that check.
-/
namespace Queen75.Third
open Queen75.Imbalance M108
set_option maxHeartbeats 3000000

private def modelOptions (xs : List Int) : Bool :=
  looseThree.contains xs || [19,21,23,25,27,29,31,33,35,37].any fun A : Int =>
    (xs ++ xs.map Neg.neg).all (fullChain A 1).contains

private theorem alt_ok : models.all modelOptions = true := by decide +kernel

theorem Unbalanced.reject {qs : List Cell} {i j : Nat} {a z r d s : Int}
    (bad : Unbalanced qs i j a z r d s) : False := by
  obtain ⟨w,_,yr,tr,c⟩ := bad
  obtain ⟨x,ds,ss,px,pair⟩ := w.loose yr tr c
  obtain ⟨zs,mem,pm⟩ := normalized walk_ok pair
  have sub : part4 (X qs i a) z ⊆ zs ++ zs.map Neg.neg := by
    intro v hv
    have v' : v ∈ x ∨ -v ∈ x := by
      rcases px with h|h
      · exact .inl (h.symm.subset hv)
      · exact .inr (h.symm.subset (List.mem_map_of_mem hv))
    have f : v ∈ zs ∨ -v ∈ zs := by
      rcases pm with h|h
      · exact v'.imp (fun m => h.subset m) (fun m => h.subset m)
      · rcases v' with k|k
        · exact .inr (h.subset (List.mem_map_of_mem k))
        · exact .inl (h.subset (List.mem_map.mpr ⟨_,k,by omega⟩))
    exact List.mem_append.mpr (f.imp_right fun k => List.mem_map.mpr ⟨_,k,by omega⟩)
  have total : X qs i a ⊆ zs ++ zs.map Neg.neg := by
    intro v hv
    have hp := (w.b.xb _ hv).2.2
    have pz := w.pz
    have o := w.o.1
    by_cases e : v%4=z%4
    · exact sub (part4_mem.mpr ⟨hv,e⟩)
    have h := sub (part4_mem.mpr ⟨w.b.ax.sym _ hv,by omega⟩)
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,by omega⟩))
    · obtain ⟨y,hy,k⟩ := List.mem_map.mp h
      exact List.mem_append.mpr (.inl (by rwa [show v=y by omega]))
  have l : (X qs i a).length = 20 := w.b.ax.size
  have ll : zs.length = 10 := by
    rcases pm with h|h <;> have := h.length_eq <;> simpa [pair.lx] using this.symm
  have p := Large.perm_of_subset (show (X qs i a).Nodup from w.b.ax.nd) total (by rw [l,List.length_append,List.length_map,ll])
  have check := List.all_eq_true.mp alt_ok _ mem
  simp only [modelOptions,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,
    List.all_eq_true] at check
  rcases check with h|⟨A,h,hit⟩
  · exact w.b.reject_three w.o h p
  · have ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    apply w.b.reject_chain w.o ba
    exact Large.perm_of_subset (show (X qs i a).Nodup from w.b.ax.nd) (fun t ht => hit _ (total ht))
      (by rw [l]; simp [fullChain,outer])

theorem exclusions : ExcludePattern ((20,17),(19,18)) ∧ ExcludePattern ((20,18),(19,18)) :=
  exclude (fun _ _ _ _ _ _ _ b => b.reject) (fun _ _ _ _ _ _ _ _ w => w.reject)
    (fun _ _ _ _ _ _ _ _ w => w.reject)

end Queen75.Third
