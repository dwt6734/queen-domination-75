import Queen75.RadiiData
import Queen75.Exceptional

/-!
# Positive radii of a symmetric square of order twenty

Removing a possible central label and taking one representative of
each pair leaves ten axis radii and nine positive labels. Fix the
largest axis radius A. The nine remaining radii require distinct
labels of the form A-y or A+y, exhausting the available labels.
-/
namespace Queen75.Radii
open Queen75.Imbalance

private theorem tight {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (hl : xs.length = ys.length) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => rw [List.eq_nil_of_length_eq_zero hl.symm]
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    have m : a ∈ ys := sub List.mem_cons_self
    refine (List.perm_cons_erase m).trans (List.Perm.cons a (ih hn ?_ ?_))
    · intro x hx
      have hne : x ≠ a := by rintro rfl; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (sub (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem m,← hl,List.length_cons]
      omega

def pick (A : Nat) (ks : List Nat) (y : Nat) : Nat :=
  if A-y ∈ ks then A-y else A+y

private theorem maximum_choices {xs ks : List Nat}
    (lx : xs.length = 10) (lk : ks.length = 9) (nx : xs.Nodup)
    (cov : ∀ x ∈ xs, ∀ y ∈ xs, y < x → x-y ∈ ks ∨ x+y ∈ ks)
    {A : Nat} (ha : A ∈ xs) (hmax : ∀ y ∈ xs, y ≤ A) :
    ks.Perm ((xs.erase A).map (pick A ks)) := by
  have small (y : Nat) (hy : y ∈ xs.erase A) : y < A := by
    have := hmax y (List.erase_subset hy)
    have ne : y ≠ A := fun e => nx.not_mem_erase (e ▸ hy)
    omega
  refine tight ?_ ?_ (by rw [List.length_map,List.length_erase_of_mem ha,lx,lk])
  · rw [List.Nodup,List.pairwise_map]
    apply (nx.erase A).imp_of_mem
    intro x y hx hy ne
    have := small _ hx
    have := small _ hy
    change pick A ks x ≠ pick A ks y
    unfold pick
    split <;> split <;> omega
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have hit := cov _ ha y (List.erase_subset hy) (small _ hy)
    unfold pick
    split
    · assumption
    · exact hit.resolve_left (by assumption)

theorem Valid.choices {xs ks : List Nat} (h : Valid xs ks)
    {A : Nat} (ha : A ∈ xs) (hmax : ∀ y ∈ xs, y ≤ A) :
    ks.Perm ((xs.erase A).map (pick A ks)) :=
  maximum_choices h.lx h.lk (h.sx.imp (by intros; omega)) h.cov ha hmax

theorem top {xs ks : List Nat} (v : Valid xs ks)
    {A : Nat} (ha : A ∈ xs) (mx : ∀ x ∈ xs, x ≤ A) :
    ∀ k ∈ ks, ∃ y ∈ xs, y < A ∧ (k=A-y ∨ k=A+y) := by
  intro k hk
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ((v.choices ha mx).subset hk)
  have nd : xs.Nodup := v.sx.imp (by intros; omega)
  have ne : y ≠ A := fun e => nd.not_mem_erase (e ▸ hy)
  have m := List.erase_subset hy
  have := mx _ m
  refine ⟨y,m,by omega,?_⟩
  unfold pick
  split <;> simp

/-- Each slot from A uses just one of its two possible labels. -/
theorem excl {xs ks : List Nat} (v : Valid xs ks)
    {A : Nat} (ha : A ∈ xs) (mx : ∀ x ∈ xs, x ≤ A) :
    ∀ y ∈ xs, y < A → A-y ∈ ks → A+y ∈ ks → False := by
  intro y hy _ minus plus
  obtain ⟨z,hz,e⟩ := List.mem_map.mp ((v.choices ha mx).subset plus)
  have := mx z (List.erase_subset hz)
  have := (v.bx _ hy).1
  unfold pick at e
  split at e
  · omega
  · rename_i nz
    exact nz ((show y = z by omega) ▸ minus)

private def positive (zs : List Int) : List Nat :=
  ((zs.filter (fun z => decide (0 < z))).map Int.toNat).mergeSort
    (fun x y => decide (x ≤ y))

private theorem positive_mem {zs : List Int} {x : Nat} :
    x ∈ positive zs ↔ (x:Int) ∈ zs ∧ 0 < x := by
  rw [positive,(List.mergeSort_perm _ _).mem_iff,List.mem_map]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hz
    have pos := of_decide_eq_true hp
    exact ⟨(show z = (x:Int) by omega) ▸ hm,by omega⟩
  · rintro ⟨hm,hp⟩
    exact ⟨_,List.mem_filter.mpr ⟨hm,decide_eq_true (by omega)⟩,by omega⟩

private theorem positive_sorted {zs : List Int} (nd : zs.Nodup) :
    (positive zs).Pairwise (· < ·) := by
  let le := fun x y : Nat => decide (x ≤ y)
  let ts := zs.filter (fun z => decide (0 < z))
  have h : (ts.map Int.toNat).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have nt : ts.Nodup := nd.sublist List.filter_sublist
    apply nt.imp_of_mem
    intro x y hx hy ne
    have := of_decide_eq_true (List.mem_filter.mp hx).2
    have := of_decide_eq_true (List.mem_filter.mp hy).2
    change x.toNat ≠ y.toNat
    omega
  have np : (positive zs).Nodup := (List.mergeSort_perm _ le).symm.nodup h
  have sorted : (positive zs).Pairwise (fun x y => le x y = true) :=
    List.sorted_mergeSort (le := le) (by simp [le]; intros; omega)
      (by simp [le]; intros; omega) _
  exact (sorted.and np).imp (by rintro x y ⟨hs,ne⟩; have := of_decide_eq_true hs; omega)

theorem mem_signs {z : Int} {xs : List Nat} :
    z ∈ signs xs ↔ ∃ x ∈ xs, z = (x:Int) ∨ z = -(x:Int) := by
  rw [signs,List.mem_append]
  constructor
  · rintro (h|h) <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    · exact ⟨x,hx,.inl rfl⟩
    · exact ⟨x,hx,.inr rfl⟩
  · rintro ⟨x,hx,rfl|rfl⟩
    · exact .inl (List.mem_map.mpr ⟨x,hx,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨x,hx,rfl⟩)

private theorem halves {zs : List Int} (nd : zs.Nodup) (sym : Symmetric zs)
    (nz : 0 ∉ zs) : zs.Perm (signs (positive zs)) := by
  have nr : (positive zs).Nodup := (positive_sorted nd).imp (by intros; omega)
  have nn : (signs (positive zs)).Nodup := by
    rw [signs,List.Nodup,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]
      exact nr.imp (by intro x y ne; change (x:Int) ≠ (y:Int); omega)
    · rw [List.pairwise_map]
      exact nr.imp (by intros; omega)
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have := (positive_mem.mp hu).2
      change (u:Int) ≠ -(v:Int)
      omega
  have sub : signs (positive zs) ⊆ zs := by
    intro z hz
    obtain ⟨x,hx,rfl|rfl⟩ := mem_signs.mp hz
    · exact (positive_mem.mp hx).1
    · exact sym _ (positive_mem.mp hx).1
  have rev : zs ⊆ signs (positive zs) := by
    intro z hz
    have ne : z ≠ 0 := fun e => nz (e ▸ hz)
    apply mem_signs.mpr
    by_cases pos : 0 < z
    · exact ⟨z.toNat,positive_mem.mpr ⟨(show z = (z.toNat:Int) by omega) ▸ hz,by omega⟩,
        .inl (by omega)⟩
    · exact ⟨(-z).toNat,positive_mem.mpr
        ⟨(show -z = ((-z).toNat:Int) by omega) ▸ sym _ hz,by omega⟩,.inr (by omega)⟩
  exact tight nn sub (Nat.le_antisymm (size_subset nn sub) (size_subset nd rev))

/-- Convert the signed square to its positive radii. The zero positions
and the bound on the positive labels follow from the other hypotheses. -/
theorem reduce_square {zs ls : List Int}
    (nz : zs.Nodup) (nl : ls.Nodup) (lz : zs.length = 20) (ll : ls.length = 19)
    (sz : ∀ z ∈ zs, -z ∈ zs) (sl : ∀ l ∈ ls, -l ∈ ls)
    (bz : ∀ z ∈ zs, -37 ≤ z ∧ z ≤ 37)
    (pz : ∀ x ∈ zs, ∀ y ∈ zs, x%2 = y%2)
    (pl : ∀ l ∈ ls, l%2 = 0) (cov : ZI.Cover zs zs ls ls) :
    ∃ xs ks : List Nat, Valid xs ks ∧ zs.Perm (signs xs) ∧ ls.Perm (0 :: signs ks) := by
  have zero : 0 ∈ ls := by
    apply Classical.byContradiction
    intro h
    have := symmetric_even nl sl h
    omega
  have nozero := symmetric_no_zero nz sz (by rw [lz])
  have er : Symmetric (ls.erase 0) := by
    intro l hl
    have ne : l ≠ 0 := fun eq => nl.not_mem_erase (eq ▸ hl)
    exact (List.mem_erase_of_ne (show -l ≠ 0 by omega)).mpr (sl l (List.erase_subset hl))
  have px := halves nz sz nozero
  have pk := (List.perm_cons_erase zero).trans
    (List.Perm.cons 0 (halves (nl.erase 0) er nl.not_mem_erase))
  let xs := positive zs
  let ks := positive (ls.erase 0)
  have lx : xs.length = 10 := by
    have h := px.length_eq
    simp only [signs,List.length_append,List.length_map] at h
    unfold xs
    omega
  have lk : ks.length = 9 := by
    have h := pk.length_eq
    simp only [signs,List.length_cons,List.length_append,List.length_map] at h
    unfold ks
    omega
  have nx : xs.Nodup := (positive_sorted nz).imp (by intros; omega)
  have bx (x : Nat) (hx : x ∈ xs) : 0 < x ∧ x ≤ 37 := by
    have h := positive_mem.mp hx
    have := bz _ h.1
    omega
  have hit : ∀ x ∈ xs, ∀ y ∈ xs, y < x → x-y ∈ ks ∨ x+y ∈ ks := by
    intro x hx y hy lt
    rcases cov _ (positive_mem.mp hy).1 _ (positive_mem.mp hx).1 with hd|hs
    · left
      refine positive_mem.mpr ⟨(List.mem_erase_of_ne (by omega : ((x-y:Nat):Int) ≠ 0)).mpr ?_,
        by omega⟩
      rw [show ((x-y:Nat):Int) = (x:Int) - y by omega]
      exact hd
    · right
      refine positive_mem.mpr ⟨(List.mem_erase_of_ne (by omega : ((x+y:Nat):Int) ≠ 0)).mpr ?_,
        by omega⟩
      rw [show ((x+y:Nat):Int) = (x:Int) + y by omega]
      exact hs
  refine ⟨xs,ks,⟨lx,lk,positive_sorted nz,positive_sorted (nl.erase 0),bx,?_,?_,?_,hit⟩,px,pk⟩
  · intro k hk
    obtain ⟨_,_,A,ha,_,mx⟩ := extremes nx (by omega)
    have p := maximum_choices lx lk nx hit ha (fun t ht => (mx t ht).2)
    obtain ⟨y,hy,e⟩ := List.mem_map.mp (p.subset hk)
    have := bx A ha
    have := bx _ (List.erase_subset hy)
    have := (positive_mem.mp hk).2
    unfold pick at e
    split at e <;> omega
  · intro x hx y hy
    have := pz _ (positive_mem.mp hx).1 _ (positive_mem.mp hy).1
    omega
  · intro k hk
    have := pl _ (List.erase_subset (positive_mem.mp hk).1)
    omega

end Queen75.Radii
