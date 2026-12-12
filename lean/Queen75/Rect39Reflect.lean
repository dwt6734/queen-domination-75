import Queen75.FortyShort
import Queen75.FortyLocal

/-!
# The 39 by 37 grid with a 20 by 19 parity rectangle

The first colour has common diagonal labels by column reflection.
For the second colour, matching *sums* suffice to make the supports
equal, even though the remaining rectangle has only eighteen rows.
This proof compares two covers of the very same symmetric column list.
-/
namespace Queen75.Rect39
open Queen75.ZI Queen75.Imbalance Queen75.Unpaired

private def rank (r : Nat) := coeff (19-r) 19 19 - coeff 19 (19-r) 19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem ranks : (List.range 18).all (fun n => decide (rank (n+2) ≠ 0)) = true := by
  decide +kernel

/-- Reflection in the 20 columns needs just one extra moment. -/
theorem reflected {X R J K : List Int}
    (nx : X.Nodup) (nr : R.Nodup) (xx : Symmetric X)
    (cx : Cover X R J K) (lx : X.length = 20) (lr : R.length = 18)
    (lj : J.length = 19) (lk : K.length = 19) (zero : J.sum = K.sum) :
    ∀ z, z ∈ J ↔ z ∈ K := by
  have flip : Cover X R K J := by
    intro x hx r hr
    simpa only [Int.sub_neg,← Int.sub_eq_add_neg] using (cx (-x) (xx x hx) r hr).symm
  apply mem_of_E (lj.trans lk.symm)
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hi
    by_cases z : r=0
    · simp [z,E_zero]
    by_cases o : r=1
    · simp only [o,E_one,zero]
    have e := compare_reflected (r:=r) (i:=0) (j:=r-2)
      nx nx nr cx flip (lj.trans lk.symm) rfl (by omega) (by omega) (by omega)
      (fun _ _ => rfl) (fun m hm => ih m hm (by omega)) (by omega)
    rw [Int.sub_self,Int.zero_mul,Int.zero_add,lj,lx] at e
    have d := List.all_eq_true.mp ranks (r-2) (List.mem_range.mpr (by omega))
    rw [show r-2+2=r by omega] at d
    apply Int.sub_eq_zero.mp
    exact (Int.mul_eq_zero.mp e).resolve_right (show rank r ≠ 0 from of_decide_eq_true d)

/-- The four subgrids in coordinates shifted by a common column origin
and an arbitrary integral row origin. -/
structure Grid (X T Y R H J K : List Int) : Prop where
  nx : X.Nodup
  nt : T.Nodup
  ny : Y.Nodup
  nr : R.Nodup
  nh : H.Nodup
  lx : X.length = 20
  lt : T.length = 19
  ly : Y.length = 19
  lr : R.length = 18
  lh : H.length = 19
  lj : J.length = 19
  lk : K.length = 19
  xx : Symmetric X
  sx : X.sum = 0
  xy : Cover X Y H H
  tr : Cover T R H H
  xr : Cover X R J K
  ty : Cover T Y J K
  px : ∃ p : Int, (∀ x ∈ X, x%2=p) ∧ (∀ x ∈ T, x%2=1-p)
  py : ∃ p : Int, (∀ y ∈ Y, y%2=p) ∧ (∀ y ∈ R, y%2=1-p)
  bx : ∀ x ∈ X, -37 ≤ x ∧ x ≤ 37

variable {X T Y R H J K : List Int}

theorem Grid.common (g : Grid X T Y R H J K) (zero : J.sum = K.sum) :
    Cover X R J J ∧ Cover T Y J J := by
  have e := reflected g.nx g.nr g.xx g.xr g.lx g.lr g.lj g.lk zero
  exact ⟨fun x hx r hr => (g.xr x hx r hr).imp id (e _).mpr,
    fun t ht y hy => (g.ty t ht y hy).imp id (e _).mpr⟩

/-- If the origin is vacant then the 19-label lists have their
multiplicities determined as well. -/
theorem Grid.origin (g : Grid X T Y R H J K) (zero : J.sum = K.sum)
    (vac : 0 ∈ T) : J.Perm Y ∧ K.Perm Y ∧ ∃ e, H.Perm (e::R) := by
  have p : Y ⊆ J := by
    intro y hy
    simpa only [Int.sub_zero,Int.add_zero,or_self] using (g.common zero).2 0 vac y hy
  have q : R ⊆ H := by
    intro y hy
    simpa only [Int.sub_zero,Int.add_zero,or_self] using g.tr 0 vac y hy
  have eqs {l : List Int} (h : Y ⊆ l) (len : l.length = 19) : l.Perm Y := by
    obtain ⟨u,hu⟩ := Even.extraction _ _ g.ny h
    have := hu.length_eq
    rw [List.length_append,len,g.ly] at this
    rwa [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),List.append_nil] at hu
  refine ⟨eqs p g.lj,eqs (fun y hy =>
    (reflected g.nx g.nr g.xx g.xr g.lx g.lr g.lj g.lk zero y).mp (p hy)) g.lk,?_⟩
  obtain ⟨u,hu⟩ := Even.extraction _ _ g.nr q
  have := hu.length_eq
  rw [List.length_append,g.lh,g.lr] at this
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show u.length=1 by omega)
  exact ⟨e,hu.trans (List.perm_append_comm)⟩

/-- Away from the vacant origin the other column class admits
exactly one new reflected column. -/
theorem Grid.extend (g : Grid X T Y R H J K) (zero : J.sum = K.sum)
    (vac : 0 ∉ T) :
    (mirror T).length = 20 ∧ (∃ z ∈ T, (mirror T).Perm (-z::T)) ∧
    Cover (mirror T) Y J J ∧ Cover (mirror T) R H H := by
  have c := mirror_cover (g.common zero).2
  have sub : T ⊆ mirror T := fun _ hx => mem_mirror.mpr (.inl hx)
  have l := size_subset g.nt sub
  have nt : (mirror T).Nodup := nd_distinct _
  have n := symmetric_even nt (mirror_symm T) (by simpa [mem_mirror] using vac)
  have lt := g.lt
  have ly := g.ly
  have lj := g.lj
  have u := Spacing.two_directions nt g.ny (by omega) (by omega) c
  obtain ⟨ys,pe⟩ := Even.extraction _ _ g.nt sub
  have := pe.length_eq
  rw [List.length_append] at this
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (show ys.length=1 by omega)
  have p : (mirror T).Perm (e::T) := pe.trans List.perm_append_comm
  have ne := (List.nodup_cons.mp (p.nodup nt)).1
  have me : e ∈ mirror T := p.symm.subset (List.mem_cons_self ..)
  exact ⟨by omega,⟨-e,(mem_mirror.mp me).resolve_left ne,by rwa [Int.neg_neg]⟩,
    c,mirror_cover g.tr⟩

end Queen75.Rect39
