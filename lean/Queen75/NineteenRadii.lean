import Queen75.NineteenBoard
import Queen75.SquareRadii

/-!
# The two smaller axes in the 39 by 38 grid

At an extreme of one axis, the ten label magnitudes give at most
ten radii on the other axis. If the extreme of R exceeded that of
T, the zero label could not be used and T would have at most 18
signed positions. Thus an extreme of T determines nine radii of R
up to the deletion of a single entry from a list of ten.
-/
namespace Queen75.Nineteen
open Queen75.Radii

def C (M : Nat) (ks : List Nat) : List Nat :=
  (0::ks).map (fun k : Nat => ((M:Int)-k).natAbs)

def U (M : Nat) (ks rs : List Nat) : List Nat :=
  (List.range (M+1)).filter fun t => (t%2 == M%2) &&
    rs.all fun r => (0::ks).contains (((t:Int)-r).natAbs) || (0::ks).contains (t+r)

variable {Z T R K H : List Int} {p : Int} {ks : List Nat}

theorem mem_U {M t : Nat} {rs : List Nat} :
    t ∈ U M ks rs ↔ t ≤ M ∧ t%2 = M%2 ∧
      ∀ r ∈ rs, ((t:Int)-r).natAbs ∈ 0::ks ∨ t+r ∈ 0::ks := by
  simp only [U,List.mem_filter,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    beq_iff_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem]

theorem signs_abs {z : Int} {xs : List Nat} :
    z ∈ signs xs ↔ z.natAbs ∈ xs := by
  rw [mem_signs]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [show z.natAbs = x by omega]
    exact hx
  · intro h
    exact ⟨_,h,by omega⟩

private theorem label_magnitude (pk : K.Perm (0 :: signs ks))
    {z : Int} (hz : z ∈ K) : z.natAbs ∈ 0::ks := by
  rcases List.mem_cons.mp (pk.subset hz) with rfl|hm
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (signs_abs.mp hm)

/-- Signed coverage projected to the radii of the two axes. -/
theorem Grid.magnitude_hit (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks))
    {r t : Int} (hr : r ∈ R) (ht : t ∈ T) :
    ((t.natAbs:Int)-r.natAbs).natAbs ∈ 0::ks ∨ t.natAbs+r.natAbs ∈ 0::ks := by
  have h (z : Int) (hz : z ∈ K) (eq : z = t-r ∨ z = t+r) :
      ((t.natAbs:Int)-r.natAbs).natAbs ∈ 0::ks ∨ t.natAbs+r.natAbs ∈ 0::ks := by
    have hit := label_magnitude pk hz
    rcases show ((t.natAbs:Int)-r.natAbs).natAbs = z.natAbs ∨
        t.natAbs+r.natAbs = z.natAbs by omega with e|e
    · exact Or.inl (e.symm ▸ hit)
    · exact Or.inr (e.symm ▸ hit)
  rcases g.tr _ hr _ ht with hd|hs
  · exact h _ hd (.inl rfl)
  · exact h _ hs (.inr rfl)

theorem Grid.ksLength (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks)) :
    ks.length = 9 := by
  have h := pk.length_eq
  simp only [g.lk,List.length_cons,signs,List.length_append,List.length_map] at h
  omega

private theorem top_axis (g : Grid Z T R K H p) :
    ∃ t ∈ T, ∀ u ∈ T, u.natAbs ≤ t.natAbs := by
  letI : Std.Antisymm (fun x y : Nat => x ≤ y) := ⟨by intros; omega⟩
  cases h : (T.map Int.natAbs).max? with
  | none =>
    have e := congrArg List.length (List.max?_eq_none_iff.mp h)
    simp only [List.length_map,g.lt,List.length_nil] at e
    omega
  | some M =>
    obtain ⟨hm,ub⟩ := (List.max?_eq_some_iff Nat.le_refl (by intros; omega)
      (fun _ _ _ => Nat.max_le)).mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨t,ht,fun _ hu => ub _ (List.mem_map_of_mem hu)⟩

private theorem min_radius (g : Grid Z T R K H p)
    {M : Nat} (mt : ∀ t ∈ T, t.natAbs ≤ M) : 18 ≤ M := by
  let f := fun t : Int => (t+M).toNat/2
  have nd : (T.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply g.nt.imp_of_mem
    intro x y hx hy ne
    have := g.pt _ hx
    have := g.pt _ hy
    have := mt _ hx
    have := mt _ hy
    change (x+M).toNat/2 ≠ (y+M).toNat/2
    omega
  have sub : T.map f ⊆ List.range (M+1) := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    have := mt _ ht
    rw [List.mem_range]
    unfold f
    omega
  have l := size_subset nd sub
  rw [List.length_map,g.lt,List.length_range] at l
  omega

/-- If a row exceeded all column magnitudes, the nine nonzero label
magnitudes would supply at most eighteen signed columns. -/
theorem Grid.upper_R (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks))
    {M : Nat} (mt : ∀ t ∈ T, t.natAbs ≤ M) :
    ∀ r ∈ R, r.natAbs ≤ M := by
  intro r hr
  by_cases test : r.natAbs ≤ M
  · exact test
  let ds := ks.map (fun k : Nat => ((r.natAbs:Int)-k).natAbs)
  have sub : T ⊆ signs ds := by
    intro t ht
    apply signs_abs.mpr
    have := mt t ht
    rcases g.magnitude_hit pk hr ht with h|h
    · have nz : ((t.natAbs:Int)-r.natAbs).natAbs ≠ 0 := by omega
      have m := (List.mem_cons.mp h).resolve_left nz
      exact List.mem_map.mpr ⟨_,m,by omega⟩
    · have nz : t.natAbs + r.natAbs ≠ 0 := by omega
      have m := (List.mem_cons.mp h).resolve_left nz
      exact List.mem_map.mpr ⟨_,m,by omega⟩
  have l := size_subset g.nt sub
  simp only [g.lt,signs,ds,List.length_append,List.length_map,g.ksLength pk] at l
  omega

private theorem candidate (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks))
    {t : Int} (ht : t ∈ T) (mx : ∀ u ∈ T, u.natAbs ≤ t.natAbs) :
    ∀ r ∈ R, r.natAbs ∈ C t.natAbs ks := by
  intro r hr
  have := g.upper_R pk mx _ hr
  rcases g.magnitude_hit pk hr ht with h|h
  · exact List.mem_map.mpr ⟨_,h,by omega⟩
  · exact List.mem_map.mpr ⟨_,h,by omega⟩

private theorem positive_rows (g : Grid Z T R K H p) :
    ∃ rs : List Int, rs.Nodup ∧ rs.length = 9 ∧
      (∀ r ∈ rs, r ∈ R ∧ 0 < r) ∧ R.Perm (rs ++ rs.map Neg.neg) := by
  let rs := R.filter (fun r => decide (0 < r))
  have mem (r : Int) : r ∈ rs ↔ r ∈ R ∧ 0 < r := by simp [rs]
  have nr : rs.Nodup := g.nr.sublist List.filter_sublist
  have nd : (rs ++ rs.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨nr,nr.imp (by intros; omega),?_⟩
    intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    have := ((mem _).mp hr).2
    have := ((mem _).mp hx).2
    omega
  have sub : rs ++ rs.map Neg.neg ⊆ R := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact ((mem _).mp h).1
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact g.sr _ ((mem _).mp hs).1
  have rev : R ⊆ rs ++ rs.map Neg.neg := by
    intro r hr
    have ne : r ≠ 0 := fun e => g.rr0 (e ▸ hr)
    by_cases h : 0 < r
    · exact List.mem_append.mpr (.inl ((mem _).mpr ⟨hr,h⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨-r,(mem _).mpr ⟨g.sr _ hr,by omega⟩,by omega⟩))
  obtain ⟨u,p⟩ := Even.extraction _ _ nd sub
  have l := p.length_eq
  have m := size_subset g.nr rev
  simp only [List.length_append,List.length_map,g.lr] at l m
  rw [List.eq_nil_of_length_eq_zero (show u.length=0 by omega),List.append_nil] at p
  exact ⟨rs,nr,by omega,fun r => (mem r).mp,p⟩

private theorem delete_one (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks))
    {t : Int} (ht : t ∈ T) (mx : ∀ u ∈ T, u.natAbs ≤ t.natAbs) :
    ∃ e ∈ C t.natAbs ks, R.Perm (signs ((C t.natAbs ks).erase e)) := by
  let cs := C t.natAbs ks
  obtain ⟨rs,nd,lr,mem,pr⟩ := positive_rows g
  have sub : rs ⊆ cs.map Int.ofNat := by
    intro r hr
    obtain ⟨m,pos⟩ := mem _ hr
    refine List.mem_map.mpr ⟨_,candidate g pk ht mx _ m,?_⟩
    change (r.natAbs:Int) = r
    omega
  obtain ⟨u,hp⟩ := Even.extraction _ _ nd sub
  have l := hp.length_eq
  simp only [cs,C,List.length_append,List.length_map,List.length_cons,g.ksLength pk,lr] at l
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show u.length=1 by omega)
  have p1 : (cs.map Int.ofNat).Perm (z :: rs) := hp.trans List.perm_append_comm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (p1.symm.subset List.mem_cons_self)
  have p2 := (List.perm_cons_erase he).map Int.ofNat
  rw [List.map_cons] at p2
  have p3 := (p1.symm.trans p2).cons_inv
  refine ⟨e,he,pr.trans (p3.append ?_)⟩
  have p4 := p3.map Neg.neg
  rw [List.map_map] at p4
  exact p4

/-- Regardless of which signs occur among the columns, each of their
magnitudes must fit every positive row radius. -/
theorem Grid.admissible (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks))
    {rs : List Nat} (pr : R.Perm (signs rs))
    {M : Nat} (mt : ∀ t ∈ T, t.natAbs ≤ M) (pm : (M:Int)%2 = 1-p) :
    ∀ t ∈ T, t.natAbs ∈ U M ks rs := by
  intro t ht
  have := g.pt _ ht
  refine mem_U.mpr ⟨mt t ht,by omega,?_⟩
  intro r hr
  have hm : (r:Int) ∈ R := pr.symm.subset (mem_signs.mpr ⟨_,hr,.inl rfl⟩)
  exact g.magnitude_hit pk hm ht

/-- The candidates are a list, so deleting a single occurrence also
handles a repeated value arising from two different labels. -/
theorem Grid.radius (g : Grid Z T R K H p) (pk : K.Perm (0 :: signs ks)) :
    ∃ (M e : Nat), 18 ≤ M ∧ M ≤ 55 ∧ (M:Int)%2 = 1-p ∧
      (∃ t ∈ T, t.natAbs = M) ∧ e ∈ C M ks ∧
      R.Perm (signs ((C M ks).erase e)) ∧
      (∀ r ∈ (C M ks).erase e, 0 < r ∧ r ≤ 37 ∧ r ≤ M ∧ r%2 = M%2) ∧
      T ⊆ signs (U M ks ((C M ks).erase e)) ∧
      M ∈ U M ks ((C M ks).erase e) ∧
      10 ≤ (U M ks ((C M ks).erase e)).length := by
  obtain ⟨t,ht,mx⟩ := top_axis g
  obtain ⟨e,he,pr⟩ := delete_one g pk ht mx
  have := g.bt _ ht
  have := g.pt _ ht
  have pm : (t.natAbs:Int)%2 = 1-p := by omega
  have hit := g.admissible pk pr mx pm
  have sub : T ⊆ signs (U t.natAbs ks ((C t.natAbs ks).erase e)) :=
    fun _ hu => signs_abs.mpr (hit _ hu)
  refine ⟨t.natAbs,e,min_radius g mx,by omega,pm,⟨t,ht,rfl⟩,he,pr,?_,sub,hit _ ht,?_⟩
  · intro r hr
    have hm : (r:Int) ∈ R := pr.symm.subset (mem_signs.mpr ⟨_,hr,.inl rfl⟩)
    have := g.br _ hm
    have := g.pr _ hm
    have := g.upper_R pk mx _ hm
    have ne : (r:Int) ≠ 0 := fun e => g.rr0 (e ▸ hm)
    omega
  · have h := size_subset g.nt sub
    simp only [g.lt,signs,List.length_append,List.length_map] at h
    omega

end Queen75.Nineteen
