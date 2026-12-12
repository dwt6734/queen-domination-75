import Queen75.LargeSquare

/-!
# Two local checks for the manuscript

The first result keeps repeated diagonal labels and uses the
missing-endpoint condition from Appendix A. The second checks
both orientations of the large-label argument in III.2.4.
-/
namespace Queen75.ReviewEdges

private theorem replacement {D inside : List Int} {m : Int}
    (single : (-m :: inside).Nodup) (s : inside.sum=0)
    (sub : inside ⊆ D) (n : D.length=inside.length+2)
    (missing : m ∉ D) (present : -m ∈ D) :
    D.sum ≠ 0 ∧ D.Perm ((m+D.sum) :: -m :: inside) := by
  have keep : -m :: inside ⊆ D := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact present
    exact sub h
  obtain ⟨extra,p⟩ := Even.extraction _ _ single keep
  have l := p.length_eq
  rw [List.length_append,List.length_cons] at l
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (show extra.length=1 by omega)
  have a : D.Perm (w :: -m :: inside) := p.trans List.perm_append_comm
  have t := Even.perm_sum a
  rw [List.sum_cons,List.sum_cons,s] at t
  have ne : w ≠ m := by
    intro eq
    apply missing
    rw [← eq]
    exact a.symm.subset List.mem_cons_self
  exact ⟨by omega,by rw [show m+D.sum=w by omega]; exact a⟩

/-- Appendix A. The actual list D may have repetitions.
An omitted endpoint must be the only missing reference entry,
and the sum determines the replacement, including its multiplicity. -/
theorem endpoint {D inside : List Int} {L e B : Int}
    (lpos : 0 < L) (epos : 0 < e)
    (ref : (L :: -L :: inside).Nodup) (s : inside.sum=0)
    (sub : inside ⊆ D) (len : D.length=(L :: -L :: inside).length)
    (forced : ∀ m : Int, (m=L ∨ m= -L) → m ∉ D → ((m-e).natAbs:Int)=B) :
    D.Perm (L :: -L :: inside) ∨
      (D.sum ≠ 0 ∧ ∃ m : Int, (m=L ∨ m= -L) ∧ m ∉ D ∧
        D.Perm ((m+D.sum) :: -m :: inside)) := by
  have n : D.length=inside.length+2 := by simpa using len
  have both : L ∈ D ∨ -L ∈ D := by
    by_cases u : L ∈ D
    · exact .inl u
    by_cases v : -L ∈ D
    · exact .inr v
    have := forced L (.inl rfl) u
    have := forced (-L) (.inr rfl) v
    omega
  by_cases a : L ∈ D
  · by_cases b : -L ∈ D
    · left
      apply List.Perm.symm
      apply Large.perm_of_subset ref _ len.symm
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact a
      rcases List.mem_cons.mp h with rfl|h
      · exact b
      exact sub h
    have tail : (- -L :: inside).Nodup := by
      rw [Int.neg_neg]
      exact (List.nodup_cons.mp ((List.Perm.swap _ _ _).nodup ref)).2
    obtain ⟨nz,p⟩ := replacement tail s sub n b (by rwa [Int.neg_neg])
    exact .inr ⟨nz,-L,.inr rfl,b,p⟩
  obtain ⟨nz,p⟩ := replacement (List.nodup_cons.mp ref).2 s sub n a (both.resolve_left a)
  exact .inr ⟨nz,L,.inl rfl,a,p⟩

/-- Membership in ±[k-r,k+r] with step two, when k ≥ r. -/
def band (k r z : Int) : Prop :=
  k-r ≤ (z.natAbs:Int) ∧ (z.natAbs:Int) ≤ k+r ∧ ((z.natAbs:Int)-(k-r))%2=0

/-- III.2.4. If the difference is large, the sum must be extreme. -/
theorem large_difference {k x y : Int} (lo : 19 ≤ k) (odd : k%2=1)
    (cx : ¬ band k 9 x) (ry : ¬ band k 6 y)
    (big : ((y-x).natAbs:Int)=2*k) (small : (y+x).natAbs ≤ 16)
    (even : (y+x)%2=0) : (y+x).natAbs=16 := by
  unfold band at cx ry
  omega

/-- The opposite orientation follows by reflecting the column. -/
theorem large_sum {k x y : Int} (lo : 19 ≤ k) (odd : k%2=1)
    (cx : ¬ band k 9 x) (ry : ¬ band k 6 y)
    (big : ((y+x).natAbs:Int)=2*k) (small : (y-x).natAbs ≤ 16)
    (even : (y-x)%2=0) : (y-x).natAbs=16 := by
  have nc : ¬ band k 9 (-x) := by simpa only [band,Int.natAbs_neg] using cx
  have h := large_difference lo odd nc ry (by rwa [Int.sub_neg])
    (by rwa [← Int.sub_eq_add_neg]) (by rwa [← Int.sub_eq_add_neg])
  rwa [← Int.sub_eq_add_neg] at h

end Queen75.ReviewEdges
