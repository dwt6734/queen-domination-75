import Queen75.DoubleRadiiGrid

/-!
# Union bounds on small-axis supports

One can avoid deciding which entry of the ten-element candidate list
is unused. Keep all distinct admissible radii on the second axis. On
the first axis retain any magnitude that works with at least nine of
these. Both lists are supersets of the true absolute coordinates.
-/
namespace Queen75.Double
open Queen75.Radii

def smallC (M : Nat) (ks : List Nat) : List Nat :=
  ((Nineteen.C M ks).filter (fun r => r ≤ M)).eraseDups

def bigU (M : Nat) (ks : List Nat) : List Nat :=
  (List.range (M+1)).filter fun t => (t%2 == M%2) &&
    (9 ≤ ((smallC M ks).filter fun r : Nat =>
      (0::ks).contains (((t:Int)-r).natAbs) || (0::ks).contains (t+r)).length)

variable {Z T R K D S : List Int} {p : Int} {ks zs : List Nat} {M : Nat}

private theorem dedup_loop (xs ys : List Nat) (hy : ys.Nodup) :
    (List.eraseDups.loop xs ys).Nodup ∧
    ∀ r, r ∈ List.eraseDups.loop xs ys ↔ r ∈ xs ∨ r ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.eraseDups.loop]
    exact ⟨(List.reverse_perm ys).symm.nodup hy,by simp⟩
  | cons x xs ih =>
    rw [List.eraseDups.loop]
    cases e : List.elem x ys with
    | true =>
      obtain ⟨nd,mem⟩ := ih ys hy
      refine ⟨nd,?_⟩
      intro r
      rw [mem,List.mem_cons]
      constructor
      · exact fun h => h.imp Or.inr id
      · rintro ((rfl|h)|h)
        · exact .inr (List.elem_iff.mp e)
        · exact .inl h
        · exact .inr h
    | false =>
      have n : x ∉ ys := fun h => by rw [List.elem_iff.mpr h] at e; contradiction
      obtain ⟨nd,mem⟩ := ih (x::ys) (List.nodup_cons.mpr ⟨n,hy⟩)
      refine ⟨nd,?_⟩
      intro r
      rw [mem,List.mem_cons,List.mem_cons,or_left_comm,or_assoc]

theorem smallC_nd (M : Nat) (ks : List Nat) : (smallC M ks).Nodup :=
  (dedup_loop _ [] .nil).1

theorem bigU_nd (M : Nat) (ks : List Nat) : (bigU M ks).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem mem_smallC {r : Nat} :
    r ∈ smallC M ks ↔ r ∈ Nineteen.C M ks ∧ r ≤ M := by
  unfold smallC List.eraseDups
  rw [(dedup_loop _ [] .nil).2]
  simp

theorem mem_bigU {t : Nat} :
    t ∈ bigU M ks ↔ t ≤ M ∧ t%2 = M%2 ∧
      9 ≤ ((smallC M ks).filter fun r : Nat =>
        (0::ks).contains (((t:Int)-r).natAbs) || (0::ks).contains (t+r)).length := by
  simp only [bigU,List.mem_filter,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq]

theorem Grid.params (g : Grid Z T R K D S p) (pz : Z.Perm (signs zs)) (mx : Top T R M) :
    M ∈ List.range 56 ∧ 16 ≤ M ∧ (∀ z ∈ zs, z%2 ≠ M%2 ∧ z+M ≤ 74) := by
  obtain ⟨x,hx,eq⟩ := mx.1
  have := g.bt _ hx
  have := g.pt _ hx
  refine ⟨List.mem_range.mpr (by omega),min_radius g.nt g.lt g.pt mx.2.1,?_⟩
  intro z hz
  have h : (z:Int) ∈ Z := pz.symm.subset (mem_signs.mpr ⟨z,hz,.inl rfl⟩)
  have := g.pz _ h
  have := g.diamT _ h _ hx
  omega

/-- A single pair of lists is enough for all possible deletions at
the chosen maximum. Distinctness is needed when counting the nine
surviving radii and holds for every row witness from Grid.radius. -/
theorem Grid.supports (g : Grid Z T R K D S p)
    (pk : K.Perm (0 :: signs ks)) (mx : Top T R M) :
    R ⊆ signs (smallC M ks) ∧ T ⊆ signs (bigU M ks) ∧
      9 ≤ (smallC M ks).length ∧ 9 ≤ (bigU M ks).length := by
  obtain ⟨_,_,_,_,rs,hm,sr,st,nd,lr,bd,_,_,_⟩ := g.radius pk mx
  have sub : rs ⊆ smallC M ks := by
    intro r hr
    refine mem_smallC.mpr ⟨?_,(bd _ hr).1⟩
    rcases List.mem_cons.mp hm with rfl|h
    · exact hr
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact List.erase_subset hr
  have sR : R ⊆ signs (smallC M ks) :=
    fun _ hr => Nineteen.signs_abs.mpr (sub (Nineteen.signs_abs.mp (sr hr)))
  have sT : T ⊆ signs (bigU M ks) := by
    intro t ht
    obtain ⟨b,e,hit⟩ := Nineteen.mem_U.mp (Nineteen.signs_abs.mp (st ht))
    refine Nineteen.signs_abs.mpr (mem_bigU.mpr ⟨b,e,Nat.le_trans lr (size_subset nd ?_)⟩)
    intro r hr
    refine List.mem_filter.mpr ⟨sub hr,?_⟩
    rw [Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem]
    exact hit r hr
  exact ⟨sR,sT,nine_radii g.nr g.lr sR,nine_radii g.nt g.lt sT⟩

end Queen75.Double
