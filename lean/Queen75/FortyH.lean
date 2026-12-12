import Queen75.FortyConfiguration

/-!
# Recovering the 19 even labels from the two square completions

The symmetric case uses a single row of the radius table. Otherwise
the two completions keep the same 17 labels and append opposite pairs
u,-u and v,-v. We take u < v to avoid counting both orientations.
The missing row h satisfies u + v = -2h.
-/
namespace Queen75.Forty
open Queen75.Radii

private def insertLabel (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertLabel a bs

private def sortLabels : List Int → List Int
  | [] => []
  | x :: xs => insertLabel x (sortLabels xs)

private def evenRows := table.filter fun p => p.1.all (fun n => n%2 == 0)

private def labelList (ks : List Nat) := 0 :: signs ks

private def exclusive (ks ls : List Nat) :=
  (labelList ks).filter fun u => !(labelList ls).contains u

private def mixed (zs ks ls : List Nat) : List (List Nat × Int × List Int) :=
  (exclusive ks ls).flatMap fun u =>
    ((exclusive ls ks).filter fun v => decide (u < v)).map fun v =>
      (zs, -(u+v)/2, sortLabels (v :: (labelList ks).erase (-u)))

private def entries (zs ks : List Nat) : List (List Nat × Int × List Int) :=
  ((signs zs).map fun h => (zs,h,sortLabels (labelList ks))) ++
  ((evenRows.filter fun p => p.1 == zs).flatMap fun p => mixed zs ks p.2)

/-- Each triple lists the positive column radii, the missing row and
the ordered labels. -/
def initial : List (List Nat × Int × List Int) :=
  evenRows.flatMap fun p => entries p.1 p.2

private theorem insert_perm (a : Int) (xs : List Int) :
    (a :: xs).Perm (insertLabel a xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    rw [insertLabel]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap _ _ _).trans (ih.cons b)

private theorem sort_perm (xs : List Int) : xs.Perm (sortLabels xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (ih.cons a).trans (insert_perm _ _)

variable {Z W R T H J B : List Int} {h q u v : Int} {zs ks ls : List Nat}

private theorem even_entry (c : Config Z W R T H J h q)
    (pz : Z.Perm (signs zs)) (mem : (zs,ks) ∈ table) : (zs,ks) ∈ evenRows := by
  refine List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩
  intro n hn
  have m : (n:Int) ∈ Z := pz.symm.subset (mem_signs.mpr ⟨_,hn,.inl rfl⟩)
  exact beq_iff_eq.mpr (by have := c.pz _ m; omega)

private theorem exclusive_mem
    (pk : (u :: (-u) :: B).Perm (labelList ks))
    (pl : (v :: (-v) :: B).Perm (labelList ls))
    (ne : u ≠ v) (opp : u ≠ -v) (ub : u ∉ B) : u ∈ exclusive ks ls := by
  refine List.mem_filter.mpr ⟨pk.subset List.mem_cons_self,?_⟩
  have no : u ∉ labelList ls := by
    intro hm
    have := pl.symm.subset hm
    simp only [List.mem_cons,ne,opp,ub,or_self] at this
  simp [List.contains_iff_mem,no]

private theorem mixed_case (nk : (zs,ks) ∈ evenRows) (nl : (zs,ls) ∈ evenRows)
    (nd : H.Nodup) (ph : H.Perm (u :: v :: B))
    (pk : (u :: (-u) :: B).Perm (labelList ks))
    (pl : (v :: (-v) :: B).Perm (labelList ls))
    (lt : u < v) (s : u+v = -2*h) (nh : h ≠ 0) :
    ∃ hs, (zs,h,hs) ∈ initial ∧ H.Perm hs := by
  have m := ph.nodup nd
  rw [List.nodup_cons,List.mem_cons,List.nodup_cons] at m
  have eu := exclusive_mem pk pl (by omega) (by omega) (fun e => m.1 (.inr e))
  have ev := exclusive_mem pl pk (by omega) (by omega) m.2.1
  refine ⟨sortLabels (v :: (labelList ks).erase (-u)),?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(zs,ks),nk,List.mem_append.mpr (.inr ?_)⟩
    refine List.mem_flatMap.mpr ⟨(zs,ls),List.mem_filter.mpr ⟨nl,by simp⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨u,eu,List.mem_map.mpr ⟨v,List.mem_filter.mpr
      ⟨ev,decide_eq_true lt⟩,?_⟩⟩
    change (zs, -(u+v)/2, sortLabels (v :: (labelList ks).erase (-u))) = _
    rw [show -(u+v)/2 = h by omega]
  · have take : ((-u) :: u :: B).Perm (labelList ks) :=
      (List.Perm.swap _ _ _).trans pk
    have rest := take.erase (-u)
    rw [List.erase_cons_head] at rest
    exact (ph.trans (List.Perm.swap _ _ _)).trans ((rest.cons v).trans (sort_perm _))

/-- The row and the even labels are recovered up to ordering. -/
theorem Config.initial (c : Config Z W R T H J h q) :
    ∃ zs hs, (zs,h,hs) ∈ Queen75.Forty.initial ∧ Z.Perm (signs zs) ∧ H.Perm hs := by
  obtain ⟨xs,us,m,pz,alt⟩ := c.squares
  have nk := even_entry c pz m
  refine ⟨xs,?_⟩
  rcases alt with ph|⟨x,hx,bs,vs,_,_,ph,pk,mv,pl⟩
  · refine ⟨sortLabels (labelList us),?_,pz,ph.trans (sort_perm _)⟩
    refine List.mem_flatMap.mpr ⟨(xs,us),nk,List.mem_append.mpr (.inl ?_)⟩
    exact List.mem_map.mpr ⟨h,pz.subset c.hh,rfl⟩
  · have nl := even_entry c pz mv
    have nh : h ≠ 0 := fun e => c.zz0 (e ▸ c.hh)
    have xn : x ≠ 0 := fun e => c.zz0 (e ▸ hx)
    by_cases lt : x-h < -x-h
    · obtain ⟨hs,hm,hp⟩ := mixed_case nk nl c.nh ph pk pl lt (by omega) nh
      exact ⟨hs,hm,pz,hp⟩
    · obtain ⟨hs,hm,hp⟩ := mixed_case nl nk c.nh (ph.trans (List.Perm.swap _ _ _))
        pl pk (by omega) (by omega) nh
      exact ⟨hs,hm,pz,hp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem initial_length : initial.length = 528 := by decide +kernel

end Queen75.Forty
