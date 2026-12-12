import Queen75.RadiiCert
import Queen75.SquareRadii

/-!
# Classification of the symmetric square

Let A be the largest positive radius. For every other radius y one of
A-y and A+y must be a label. There are nine disjoint pairs and nine
labels, so each pair supplies exactly one. A label k therefore forces
|A-k| to be a radius. For x > y below A this gives the necessary
disjunction recorded in stage 1. Stage 2 checks the actual signs.
-/
namespace Queen75.Radii

variable {xs ys ks ls : List Nat} {A : Nat}

private theorem sorted_eq (h : xs.Pairwise (· < ·)) (g : ys.Pairwise (· < ·))
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd ((same y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((same x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      obtain ⟨hx,nx⟩ := List.pairwise_cons.mp h
      obtain ⟨hy,ny⟩ := List.pairwise_cons.mp g
      have e : x=y := by
        rcases List.mem_cons.mp ((same x).mp List.mem_cons_self) with e|m
        · exact e
        have := hy _ m
        rcases List.mem_cons.mp ((same y).mpr List.mem_cons_self) with e|p
        · exact e.symm
        have := hx _ p
        omega
      subst y
      congr 1
      apply ih nx ny
      intro z
      by_cases eq : z=x
      · subst z
        exact iff_of_false (fun m => Nat.lt_irrefl _ (hx _ m))
          (fun m => Nat.lt_irrefl _ (hy _ m))
      · simpa [eq] using same z

private theorem inject {p q : Nat → Bool} (eq : code xs p = code xs q)
    {x : Nat} (hx : x ∈ xs) : p x = q x := by
  rw [← bit_spec hx p,← bit_spec hx q,eq]

private theorem last (xs : List Nat) (A : Nat) : A ∈ xs ++ [A] := by simp

private theorem smaller (h : Valid (ys ++ [A]) ks) (x : Nat) (hx : x ∈ ys) : x < A :=
  (List.pairwise_append.mp h.sx).2.2 _ hx _ List.mem_cons_self

private theorem largest (h : Valid (ys ++ [A]) ks) : ∀ x ∈ ys ++ [A], x ≤ A := by
  intro x hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with m|rfl
  · exact Nat.le_of_lt (smaller h x m)
  · exact Nat.le_refl _

private theorem filter_domain (h : Valid (ys ++ [A]) ks) :
    (domain A).filter ys.contains = ys := by
  apply sorted_eq _ (List.pairwise_append.mp h.sx).1
  · intro y
    rw [List.mem_filter,List.contains_iff_mem]
    refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    have m := List.mem_append_left [A] hy
    have := (h.bx _ m).1
    have := smaller h _ hy
    have := h.px y m A (last ..)
    exact List.mem_map.mpr ⟨(y-1)/2,List.mem_range.mpr (by omega),by omega⟩
  · apply List.Pairwise.filter
    rw [domain,List.pairwise_map]
    exact List.pairwise_lt_range.imp (by intros; omega)

private theorem size_lower (h : Valid (ys ++ [A]) ks) : 19 ≤ A := by
  have hl := h.lx
  have he := List.length_filter_le ys.contains (domain A)
  rw [filter_domain h,domain,List.length_map,List.length_range] at he
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

private theorem forced (h : Valid (ys ++ [A]) ks) {k : Nat} (hk : k ∈ ks) :
    outside A k ∈ ys := by
  obtain ⟨y,hy,lt,eq⟩ := top h (last ..) (largest h) k hk
  simp only [List.mem_append,List.mem_singleton] at hy
  rw [show outside A k = y by unfold outside; omega]
  exact hy.resolve_right (by omega)

private theorem first (h : Valid (ys ++ [A]) ks) :
    (stage1 A (domain A)).testBit (index A ys) = true := by
  have force (k : Nat) (hk : k ∈ ks) :
      (bit (domain A) (outside A k)).testBit (index A ys) = true := by
    have hm := forced h hk
    have hd : outside A k ∈ domain A :=
      (List.mem_filter.mp ((filter_domain h).symm ▸ hm : outside A k ∈
        (domain A).filter ys.contains)).1
    rw [index,bit_spec hd]
    exact List.contains_iff_mem.mpr hm
  apply both_spec
  · have w := weight_spec (domain A) ys.contains
    have len := h.lx
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    rw [filter_domain h,show ys.length=9 by omega] at w
    exact w
  intro x hx y hy lt
  simp only [Nat.testBit_or,Bool.or_eq_true]
  by_cases mx : x ∈ ys
  · by_cases my : y ∈ ys
    · rcases h.cov x (List.mem_append_left _ mx) y (List.mem_append_left _ my) lt with m|m
      · exact .inl (.inr (force _ m))
      · exact .inr (force _ m)
    · left; left; right
      rw [index,negBit_spec hy]
      simp [my]
  · left; left; left
    rw [index,negBit_spec hx]
    simp [mx]

private theorem plus_eq (h : Valid (ys ++ [A]) ks)
    (g : Valid (ys ++ [A]) ls) (eq : indexK A ys ks = indexK A ys ls) : ks ⊆ ls := by
  intro k hk
  obtain ⟨y,hy,lt,alt⟩ := top h (last ..) (largest h) k hk
  have m : y ∈ ys := by
    simp only [List.mem_append,List.mem_singleton] at hy
    exact hy.resolve_right (by omega)
  have p : A+y ∈ ks ↔ A+y ∈ ls := by
    rw [← List.contains_iff_mem,← List.contains_iff_mem]
    exact Bool.eq_iff_iff.mp (inject eq m)
  rcases alt with rfl|rfl
  · exact (g.cov A (last ..) y hy lt).resolve_right
      (fun hp => excl h (last ..) (largest h) y hy lt hk (p.mpr hp))
  · exact p.mp hk

private theorem second (h : Valid (ys ++ [A]) ks) :
    (stage2 A ys).testBit (indexK A ys ks) = true := by
  have force (k : Nat) (hk : k ∈ ks) :
      (labelBit A ys k).testBit (indexK A ys ks) = true := by
    obtain ⟨y,hy,lt,alt⟩ := top h (last ..) (largest h) k hk
    have m : y ∈ ys := by
      simp only [List.mem_append,List.mem_singleton] at hy
      exact hy.resolve_right (by omega)
    have pos := (h.bx y hy).1
    rw [indexK,labelBit]
    rcases alt with rfl|rfl
    · have ne := excl h (last ..) (largest h) y hy lt hk
      rw [if_neg (show ¬ A < A-y by omega),show A-(A-y)=y by omega,if_pos m,negBit_spec m]
      simp
      exact ne
    · rw [if_pos (show A < A+y by omega),show A+y-A=y by omega,bit_spec m]
      exact List.contains_iff_mem.mpr hk
  apply both_spec (full_bit ..)
  intro x hx y hy lt
  rw [Nat.testBit_or,Bool.or_eq_true]
  exact (h.cov x (List.mem_append_left _ hx) y (List.mem_append_left _ hy) lt).imp
    (force _) (force _)

private theorem complete (h : Valid (ys ++ [A]) ks) : (ys ++ [A], ks) ∈ table := by
  have c := certified (size_lower h) (h.bx A (last ..)).2
  unfold certify at c
  obtain ⟨c1,c2⟩ := Bool.and_eq_true_iff.mp c
  have f := first h
  rw [beq_iff_eq.mp c1] at f
  obtain ⟨zs,hz,ez⟩ := decode f
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c2 zs hz)
  have eq : zs = ys :=
    (beq_iff_eq.mp e).symm.trans
      ((List.filter_congr (fun _ hu => inject ez hu)).trans (filter_domain h))
  subst zs
  have g := second h
  rw [beq_iff_eq.mp s] at g
  obtain ⟨ls,hl,el⟩ := decode g
  obtain ⟨⟨us,ws⟩,hw,rfl⟩ := List.mem_map.mp hl
  obtain ⟨m,ex⟩ := List.mem_filter.mp hw
  have eqU : us = ys ++ [A] := beq_iff_eq.mp ex
  subst us
  have v := sound m
  have eqK : ks = ws := sorted_eq h.sk v.sk
    (fun _ => ⟨fun m => plus_eq h v el.symm m,fun m => plus_eq v h el m⟩)
  rw [eqK]
  exact m

/-- The 88 listed pairs are exactly the solutions of the radius conditions. -/
theorem classified {xs ks : List Nat} : Valid xs ks ↔ (xs, ks) ∈ table := by
  refine ⟨?_,sound⟩
  intro h
  have n := List.ne_nil_of_length_pos (show 0 < xs.length by rw [h.lx]; decide)
  obtain ⟨ys,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_getLast n)
  rw [eq] at h ⊢
  exact complete h

end Queen75.Radii
