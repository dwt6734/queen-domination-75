import Queen75.NineteenRadii

/-!
# Short lists for the two smaller axes in the double twenty case

Both axes may lack signs of some magnitudes.  Choose the axis attaining
the largest absolute value first.  The other axis has at least nine
distinct magnitudes among ten candidates, so we need to consider only
the original list and its single-entry deletions.  This also works if
zero occurs, or if distinct labels give the same candidate.
-/
namespace Queen75.Double
open Queen75.Radii Queen75.Nineteen

variable {T R K : List Int} {p : Int} {ks : List Nat} {M : Nat}

/-- An attained bound for the two axes, attained on the first. -/
def Top (T R : List Int) (M : Nat) : Prop :=
  (∃ t ∈ T, t.natAbs = M) ∧
  (∀ t ∈ T, t.natAbs ≤ M) ∧ (∀ r ∈ R, r.natAbs ≤ M)

theorem swap_cover (sk : Imbalance.Symmetric K) (cov : ZI.Cover T R K K) :
    ZI.Cover R T K K := by
  intro r hr t ht
  rcases cov _ ht _ hr with hd|hs
  · left
    rw [show t-r = -(r-t) by omega]
    exact sk _ hd
  · right
    rw [Int.add_comm]
    exact hs

/-- The transposed cover is available when the second axis attains
the maximum. No symmetry of either axis is required. -/
theorem orient (lt : 17 ≤ T.length) (lr : 17 ≤ R.length)
    (sk : Imbalance.Symmetric K) (cov : ZI.Cover T R K K) :
    (∃ M, Top T R M ∧ ZI.Cover T R K K) ∨
    (∃ M, Top R T M ∧ ZI.Cover R T K K) := by
  letI : Std.Antisymm (fun x y : Nat => x ≤ y) := ⟨by intros; omega⟩
  cases h : ((T ++ R).map Int.natAbs).max? with
  | none =>
    have e := congrArg List.length (List.max?_eq_none_iff.mp h)
    simp only [List.length_map,List.length_append,List.length_nil] at e
    omega
  | some M =>
    obtain ⟨hm,ub⟩ := (List.max?_eq_some_iff Nat.le_refl (by intros; omega)
      (fun _ _ _ => Nat.max_le)).mp h
    have mt : ∀ t ∈ T, t.natAbs ≤ M := fun _ ht =>
      ub _ (List.mem_map_of_mem (List.mem_append.mpr (.inl ht)))
    have mr : ∀ r ∈ R, r.natAbs ≤ M := fun _ hr =>
      ub _ (List.mem_map_of_mem (List.mem_append.mpr (.inr hr)))
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hx with ht|hr
    · exact .inl ⟨M,⟨⟨x,ht,eq⟩,mt,mr⟩,cov⟩
    · exact .inr ⟨M,⟨⟨x,hr,eq⟩,mr,mt⟩,swap_cover sk cov⟩

theorem min_radius (nt : T.Nodup) (lt : 17 ≤ T.length)
    (pt : ∀ t ∈ T, t%2 = 1-p) (mt : ∀ t ∈ T, t.natAbs ≤ M) : 16 ≤ M := by
  let f := fun t : Int => (t+M).toNat/2
  have nd : (T.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply nt.imp_of_mem
    intro x y hx hy ne
    have := pt _ hx
    have := pt _ hy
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
  rw [List.length_map,List.length_range] at l
  omega

/-- Signed coverage gives a difference or a sum of absolute values.
The same set of labels is used in both directions. -/
theorem magnitude_hit (pk : K.Perm (0 :: signs ks)) (cov : ZI.Cover T R K K)
    {r t : Int} (ht : t ∈ T) (hr : r ∈ R) :
    ((t.natAbs:Int)-r.natAbs).natAbs ∈ 0::ks ∨ t.natAbs+r.natAbs ∈ 0::ks := by
  have h (z : Int) (hz : z ∈ K) (eq : z = r-t ∨ z = r+t) :
      ((t.natAbs:Int)-r.natAbs).natAbs ∈ 0::ks ∨ t.natAbs+r.natAbs ∈ 0::ks := by
    have hit : z.natAbs ∈ 0::ks := by
      rcases List.mem_cons.mp (pk.subset hz) with rfl|hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (signs_abs.mp hm)
    rcases show ((t.natAbs:Int)-r.natAbs).natAbs = z.natAbs ∨
        t.natAbs+r.natAbs = z.natAbs by omega with e|e
    · exact Or.inl (e.symm ▸ hit)
    · exact Or.inr (e.symm ▸ hit)
  rcases cov _ ht _ hr with hd|hs
  · exact h _ hd (.inl rfl)
  · exact h _ hs (.inr rfl)

/-- Select precisely one copy of each requested value from the
candidate multiset. The unused entries are retained in the remainder. -/
private theorem select_once {xs cs : List Nat} (sub : xs ⊆ cs) :
    ∃ rs rest, rs.Nodup ∧ (∀ r, r ∈ rs ↔ r ∈ xs) ∧ cs.Perm (rs ++ rest) := by
  induction xs generalizing cs with
  | nil => exact ⟨[],cs,.nil,fun _ => Iff.rfl,.refl _⟩
  | cons x xs ih =>
    have sx : xs ⊆ cs := fun _ hx => sub (List.mem_cons_of_mem _ hx)
    by_cases hx : x ∈ xs
    · obtain ⟨rs,rest,nd,h,p⟩ := ih sx
      refine ⟨rs,rest,nd,?_,p⟩
      intro r
      rw [h,List.mem_cons]
      exact ⟨Or.inr,fun v => v.elim (fun e => e.symm ▸ hx) id⟩
    · have m : x ∈ cs := sub List.mem_cons_self
      have s : xs ⊆ cs.erase x := by
        intro r hr
        have ne : r ≠ x := by rintro rfl; exact hx hr
        exact (List.mem_erase_of_ne ne).mpr (sx hr)
      obtain ⟨rs,rest,nd,h,p⟩ := ih s
      refine ⟨x :: rs,rest,List.nodup_cons.mpr ⟨fun a => hx ((h _).mp a),nd⟩,?_,
        (List.perm_cons_erase m).trans (.cons x p)⟩
      intro r
      rw [List.mem_cons,List.mem_cons,h]

/-- There are at most two positions per radius, including when zero
occurs. This lower bound needs no assumption of closure under negation. -/
theorem nine_radii {rs : List Nat} (nr : R.Nodup) (lr : 17 ≤ R.length)
    (sub : R ⊆ signs rs) : 9 ≤ rs.length := by
  have l := size_subset nr sub
  simp only [signs,List.length_append,List.length_map] at l
  omega

/-- Deleting a single occurrence can also remove a redundant copy
when two labels yield the same radius. -/
theorem row_options {cs : List Nat} (nr : R.Nodup) (lr : 17 ≤ R.length)
    (lc : cs.length = 10) (sub : R.map Int.natAbs ⊆ cs) :
    ∃ rs ∈ (cs :: cs.map cs.erase), R ⊆ signs rs ∧ rs.Nodup ∧ 9 ≤ rs.length ∧
      (∀ r ∈ rs, ∃ y ∈ R, y.natAbs = r) := by
  obtain ⟨us,rest,nd,h,p⟩ := select_once sub
  have su : R ⊆ signs us :=
    fun _ hy => signs_abs.mpr ((h _).mpr (List.mem_map_of_mem hy))
  have lu := nine_radii nr lr su
  have l := p.length_eq
  rw [lc,List.length_append] at l
  have choice : ∃ rs ∈ (cs :: cs.map cs.erase), us.Perm rs := by
    rcases show rest.length = 0 ∨ rest.length = 1 by omega with z|o
    · rw [List.eq_nil_of_length_eq_zero z,List.append_nil] at p
      exact ⟨cs,List.mem_cons_self,p.symm⟩
    · obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp o
      have q : cs.Perm (e::us) := p.trans List.perm_append_comm
      have he : e ∈ cs := q.symm.subset List.mem_cons_self
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem he),
        (q.symm.trans (List.perm_cons_erase he)).cons_inv⟩
  obtain ⟨rs,hm,q⟩ := choice
  refine ⟨rs,hm,?_,q.nodup nd,q.length_eq ▸ lu,?_⟩
  · exact fun _ hy => signs_abs.mpr (q.subset (signs_abs.mp (su hy)))
  · exact fun r hr => List.mem_map.mp ((h r).mp (q.symm.subset hr))

/-- Projection of the two smaller axes to short lists. The witnesses
for membership in the second axis ensure that every test in U applies
even if only one of the two signs is present. -/
theorem radius (nt : T.Nodup) (nr : R.Nodup) (lt : 17 ≤ T.length) (lr : 17 ≤ R.length)
    (pt : ∀ t ∈ T, t%2 = 1-p) (pk : K.Perm (0 :: signs ks))
    (lk : ks.length = 9) (cov : ZI.Cover T R K K) (mx : Top T R M) :
    16 ≤ M ∧ (M:Int)%2 = 1-p ∧
    ∃ rs ∈ (C M ks :: (C M ks).map (C M ks).erase),
      R ⊆ signs rs ∧ T ⊆ signs (U M ks rs) ∧ rs.Nodup ∧ 9 ≤ rs.length ∧
      (∀ r ∈ rs, ∃ y ∈ R, y.natAbs = r) ∧ M ∈ U M ks rs ∧ 9 ≤ (U M ks rs).length := by
  obtain ⟨⟨x,hx,hM⟩,mt,mr⟩ := mx
  have pm : (M:Int)%2 = 1-p := by have := pt _ hx; omega
  have sub : R.map Int.natAbs ⊆ C M ks := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    have := mr _ hr
    rcases magnitude_hit pk cov hx hr with h|h
    · exact List.mem_map.mpr ⟨_,h,by omega⟩
    · exact List.mem_map.mpr ⟨_,h,by omega⟩
  have lc : (C M ks).length = 10 := by simp [C,lk]
  obtain ⟨rs,hm,sr,nd,len,hit⟩ := row_options nr lr lc sub
  have st : T ⊆ signs (U M ks rs) := by
    intro t ht
    have := pt _ ht
    refine signs_abs.mpr (mem_U.mpr ⟨mt _ ht,by omega,?_⟩)
    intro r hr
    obtain ⟨y,hy,rfl⟩ := hit _ hr
    exact magnitude_hit pk cov ht hy
  have top_hit := signs_abs.mp (st hx)
  rw [hM] at top_hit
  exact ⟨min_radius nt lt pt mt,pm,rs,hm,sr,st,nd,len,hit,
    top_hit,nine_radii nt lt st⟩

end Queen75.Double
