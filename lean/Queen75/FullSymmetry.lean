import Queen75.FullMoments
import Queen75.WideSymm

/-!
# Reflection and the symmetric case of the full rectangle

The cover is tight, so the reflected label sets are equal as lists up
to permutation. Scaling by 38 makes the three means integral and allows
us to apply the integer rectangle classification directly.
-/
namespace Queen75.Full
open Queen75.Imbalance

variable {qs : List Cell} {r : List Int} {h v : Int}

private theorem tight_perm {xs ys : List Int} (nx : xs.Nodup)
    (sub : xs ⊆ ys) (sz : xs.length = ys.length) : xs.Perm ys := by
  obtain ⟨z,p⟩ := Even.extraction _ _ nx sub
  have len := p.length_eq
  rw [List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show z.length = 0 by omega),List.append_nil] at p
  exact p.symm

/-- The 40 columns reflect about their mean. After centring, the two
directions have the same list of labels, each without repetitions. -/
theorem Data.symmetry (d : Data qs r h v) :
    Symmetric (centred (cols qs) (19*h)) ∧
      (centred (diff qs) (v-19*h)).Perm (centred (plus qs) (v+19*h)) ∧
      (centred (diff qs) (v-19*h)).Nodup ∧ (centred (plus qs) (v+19*h)).Nodup := by
  have lx : (centred (cols qs) (19*h)).length = 40 := by simp [centred,d.nx]
  have ly : (centred (rows qs) v).length = 38 := by simp [centred,d.ny]
  have ld : (centred (diff qs) (v-19*h)).length = 38 := by simp [centred,diff,d.length]
  have ls : (centred (plus qs) (v+19*h)).length = 38 := by simp [centred,plus,d.length]
  have nx := centred_nd (cols_nd qs) (19*h)
  have ny := centred_nd (rows_nd qs) v
  have h0 : (centred (cols qs) (19*h)).sum = 0 := by
    rw [centred_sum,d.nx,d.sx]; omega
  obtain ⟨t,ht,sym,matchD⟩ := ZI.reflect nx ny d.centred_cover (by omega)
    (by rw [ld,lx,ly]; unfold ZI.Width; decide)
  rw [lx,h0] at ht
  have eq : t = 0 := by omega
  subst t
  simp only [Int.zero_sub,Int.add_zero] at sym matchD
  obtain ⟨nd,ns⟩ := labels_nodup nx ny (by omega) (by omega) d.centred_cover (by omega)
  exact ⟨sym,tight_perm nd (fun x hx => (matchD x).mp hx) (by omega),nd,ns⟩

theorem Data.common_cover (d : Data qs r h v) :
    ZI.Cover (centred (cols qs) (19*h)) (centred (rows qs) v)
      (centred (diff qs) (v-19*h)) (centred (diff qs) (v-19*h)) := by
  intro x hx y hy
  exact (d.centred_cover x hx y hy).imp_right (fun h => d.symmetry.2.1.symm.subset h)

theorem Data.shape (d : Data qs r h v)
    (sy : Symmetric (centred (rows qs) v))
    (sd : Symmetric (centred (diff qs) (v-19*h))) :
    ∃ A B : Int, ZI.WideSymm (centred (cols qs) (19*h))
      (centred (rows qs) v) (centred (diff qs) (v-19*h)) A B := by
  have lx : (centred (cols qs) (19*h)).length = 40 := by simp [centred,d.nx]
  have ly : (centred (rows qs) v).length = 38 := by simp [centred,d.ny]
  have ld : (centred (diff qs) (v-19*h)).length = 38 := by simp [centred,diff,d.length]
  exact ZI.symmetric_wide (centred_nd (cols_nd qs) _) (centred_nd (rows_nd qs) _)
    d.common_cover (by omega) (by omega) (by omega) (by omega) d.symmetry.1 sy sd

/-- The sum of a reflected pair gives 38(y+y') = 2v. The bound
on the single repeated row then leaves only v=0. -/
theorem Data.v_zero (d : Data qs r h v)
    (sy : Symmetric (centred (rows qs) v)) : v = 0 := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (rows qs)
    (List.length_pos_iff.mp (by rw [d.ny]; decide))
  have hp := sy (38*y-v) (List.mem_map_of_mem hy)
  obtain ⟨y',_,e⟩ := List.mem_map.mp hp
  have := d.bv
  omega

/-! The two symmetry assumptions can also be used separately. A common
label set on a fixed 40 by 38 grid is unique. To see this, compare its
coefficients against another common label set, one degree at a time. -/
open Queen75.ZI Queen75.Unpaired

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem sum_nonzero {m : Nat} (hm : m ≤ 38) :
    coeff (38-m) 38 38 + coeff 38 (38-m) 38 ≠ 0 := by
  have tbl : (List.range 39).all (fun i =>
      decide (coeff (38-i) 38 38 + coeff 38 (38-i) 38 ≠ 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tbl m (List.mem_range.mpr (by omega)))

theorem unique_labels {xs ys ds es : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cd : Cover xs ys ds ds) (ce : Cover xs ys es es)
    (lx : xs.length = 40) (ly : ys.length = 38)
    (ld : ds.length = 38) (le : es.length = 38) (z : Int) :
    z ∈ ds ↔ z ∈ es := by
  have px : 0 < xs.length := by omega
  have py : 0 < ys.length := by omega
  have hl : ds.length = es.length := by omega
  refine mem_of_E hl ?_ z
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases mz : m = 0
    · rw [mz,E_zero,E_zero]
    have low : ∀ j, j < m → E ds j = E es j := fun j hj => ih j hj (by omega)
    have a := difference_labels (ss := ds) (i := 1) (j := m-1) hl px py low (by omega)
    have b := sum_labels (ds := es) (i := 1) (j := m-1) hl px py low (by omega)
    rw [test_zero cd,lx,ld] at a
    rw [test_zero ce,lx,le,ld] at b
    have ab : wt xs * wt ys * (E ds m - E es m) *
        (coeff (38-m) 38 38 + coeff 38 (38-m) 38) = 0 := by
      rw [Int.mul_add]
      change 0 - _ = _ * coeff (38-m) 38 38 at a
      change _ - 0 = _ * coeff 38 (38-m) 38 at b
      rw [← a,← b]; omega
    have nu := Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py)
    have h1 := (Int.mul_eq_zero.mp ab).resolve_right (sum_nonzero (by omega))
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp h1).resolve_left nu)

/-- A reflection of all rows negates the common labels and interchanges
the two directions. Uniqueness forces symmetry of the labels. -/
theorem Data.labels_of_rows (d : Data qs r h v)
    (sy : Symmetric (centred (rows qs) v)) :
    Symmetric (centred (diff qs) (v-19*h)) := by
  let ls := centred (diff qs) (v-19*h)
  have neg : Cover (centred (cols qs) (19*h)) (centred (rows qs) v)
      (ls.map Neg.neg) (ls.map Neg.neg) := by
    intro x hx y hy
    rcases d.common_cover x hx (-y) (sy _ hy) with md|ms
    · exact .inr (List.mem_map.mpr ⟨_,md,by omega⟩)
    · exact .inl (List.mem_map.mpr ⟨_,ms,by omega⟩)
  have lx : (centred (cols qs) (19*h)).length = 40 := by simp [centred,d.nx]
  have ly : (centred (rows qs) v).length = 38 := by simp [centred,d.ny]
  have ld : ls.length = 38 := by simp [ls,centred,diff,d.length]
  intro z hz
  exact (unique_labels (centred_nd (cols_nd qs) _) (centred_nd (rows_nd qs) _)
    d.common_cover neg lx ly ld (by rw [List.length_map,ld]) (-z)).mpr
      (List.mem_map_of_mem hz)

/-- In the other direction, adjoining any missing reflected row would
violate the perimeter bound. -/
theorem Data.rows_of_labels (d : Data qs r h v)
    (sd : Symmetric (centred (diff qs) (v-19*h))) :
    Symmetric (centred (rows qs) v) := by
  intro y hy
  by_cases hmem : -y ∈ centred (rows qs) v
  · exact hmem
  have cov : Cover (centred (cols qs) (19*h)) (-y :: centred (rows qs) v)
      (centred (diff qs) (v-19*h)) (centred (diff qs) (v-19*h)) := by
    intro x hx z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rcases d.common_cover x hx y hy with md|ms
      · exact .inr ((show -(y-x) = -y+x by omega) ▸ sd _ md)
      · exact .inl ((show -(y+x) = -y-x by omega) ▸ sd _ ms)
    · exact d.common_cover x hx z hz
  have ny := List.nodup_cons.mpr ⟨hmem,centred_nd (rows_nd qs) _⟩
  have lx : (centred (cols qs) (19*h)).length = 40 := by simp [centred,d.nx]
  have ly : (-y::centred (rows qs) v).length = 39 := by simp [centred,d.ny]
  have ld : (centred (diff qs) (v-19*h)).length = 38 := by simp [centred,diff,d.length]
  have := Spacing.two_directions (centred_nd (cols_nd qs) (19*h)) ny
    (by omega) (by omega) cov
  omega

end Queen75.Full
