import Queen75.NineteenBoard
import Queen75.SquareRadii
import Queen75.NineteenEnergy
import Queen75.NineteenTailDefs

/-!
# Soundness of the last-label and energy checks

A list of eighteen labels cannot cover a 20 by 19 rectangle in both
directions. Thus at least one actual column requires the missing label.
A single uncovered cell of that column supplies the label as one of
two candidates. The energy test uses an upper bound valid for any
threshold, so its soundness does not depend on sorting.
-/
namespace Queen75.Nineteen
open Queen75.Radii
open Queen75.Even (sq perm_sum extraction)
namespace Tail

private theorem signed_positions (us : List Nat) : signs us ⊆ positions us := by
  intro t ht
  obtain ⟨x,hx,rfl|rfl⟩ := mem_signs.mp ht
  · exact List.mem_append.mpr (.inl (List.mem_map_of_mem hx))
  · apply List.mem_append.mpr
    by_cases h : x=0
    · exact .inl (List.mem_map.mpr ⟨x,hx,by subst x; rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simpa⟩,rfl⟩)

private theorem count_tail (l : List Int) (c : Int) :
    sq l ≤ (l.length:Int)*(c*c) + (l.map fun x => max (x*x-c*c) 0).sum := by
  induction l with
  | nil => simp [sq]
  | cons x l ih =>
    change x*x + sq l ≤ _
    rw [List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,List.map_cons,List.sum_cons]
    have := Int.le_max_left (x*x-c*c) 0
    omega

private theorem nonneg_tail (l : List Int) (c : Int) :
    0 ≤ (l.map fun x => max (x*x-c*c) 0).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons]
    have := Int.le_max_right (x*x-c*c) 0
    omega

private theorem top_bound {T ts : List Int} (nd : T.Nodup) (lt : T.length=19)
    (sub : T ⊆ ts) : sq T ≤ top ts := by
  obtain ⟨r,p⟩ := extraction _ _ nd sub
  unfold top
  split
  · rename_i e
    have := beq_iff_eq.mp e
    have l := p.length_eq
    rw [List.length_append] at l
    rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at p
    rw [show sq T = sq ts from perm_sum (p.symm.map _)]
    exact Int.le_refl _
  · suffices ∀ c : Int, sq T ≤ 19*(c*c) + (ts.map fun x => max (x*x-c*c) 0).sum from
      this _
    intro c
    have pay := count_tail T c
    rw [lt] at pay
    have nr := nonneg_tail r c
    have parts := p.symm.map (fun x => max (x*x-c*c) 0)
    rw [List.map_append] at parts
    have s := (Full.perm_moments parts).1
    omega

private theorem retain {base : Int} {T ts : List Int} (nd : T.Nodup)
    (lt : T.length=19) (sub : T ⊆ ts) (en : 70300 ≤ base + sq T) :
    reject base ts = false := by
  have sz := Even.size nd sub
  have pay := top_bound nd lt sub
  simp only [reject,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  omega

private theorem hit_iff {hs : List Int} {t : Int} {z : Nat} :
    hit hs t z = true ↔ t-z ∈ hs ∨ t+z ∈ hs := by
  simp only [hit,Bool.or_eq_true,List.contains_iff_mem]

private theorem fits_iff {zs : List Nat} {hs : List Int} {t : Int} :
    fits zs hs t = true ↔ ∀ z ∈ zs, t-z ∈ hs ∨ t+z ∈ hs := by
  simp only [fits,List.all_eq_true,hit_iff]

/-- When a column does require another label, the first gap suffices
to locate any possible completion. -/
private theorem column_choice {zs : List Nat} {hs : List Int} {t u : Int}
    (ok : fits zs (u::hs) t = true) :
    (choices zs hs t = none ∧ fits zs hs t = true) ∨
    u ∈ (choices zs hs t).getD [] := by
  unfold choices
  cases e : zs.find? (fun z => !hit hs t z) with
  | none =>
    left
    refine ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro z hz
    have := List.find?_eq_none.mp e z hz
    simpa using this
  | some z =>
    right
    have hz := List.mem_of_find?_eq_some e
    have miss : ¬(t-z ∈ hs ∨ t+z ∈ hs) := by
      rw [← hit_iff]
      simpa using List.find?_some e
    have hv := fits_iff.mp ok z hz
    simp only [List.mem_cons] at hv
    have pick : u=t-z ∨ u=t+z := by
      rcases hv with (k|k)|(k|k)
      · exact .inl k.symm
      · exact (miss (.inl k)).elim
      · exact .inr k.symm
      · exact (miss (.inr k)).elim
    exact List.mem_filter.mpr ⟨by simpa using pick,ok⟩

private theorem all_columns {Z T H : List Int} {zs : List Nat}
    (pz : Z.Perm (signs zs)) (cov : ZI.Cover Z T H H) :
    ∀ t ∈ T, fits zs H t = true := by
  intro t ht
  apply fits_iff.mpr
  intro z hz
  exact cov _ (pz.symm.subset (mem_signs.mpr ⟨z,hz,.inl rfl⟩)) _ ht

private theorem short_cover {Z T hs : List Int} {zs : List Nat}
    (pz : Z.Perm (signs zs)) (nz : Z.Nodup) (nt : T.Nodup)
    (lz : Z.length=20) (lt : T.length=19) (lh : hs.length=18) :
    ¬ (∀ t ∈ T, fits zs hs t = true) := by
  intro h
  have c : ZI.Cover Z T hs hs := by
    intro x hx t ht
    obtain ⟨z,hz,rfl|rfl⟩ := mem_signs.mp (pz.subset hx)
    · exact fits_iff.mp (h t ht) z hz
    · simpa only [Int.sub_neg,← Int.sub_eq_add_neg] using (fits_iff.mp (h t ht) z hz).symm
  have := Spacing.two_directions nz nt (by omega) (by omega) c
  omega

private theorem retain_short {zs : List Nat} {hs T ts : List Int} {base u : Int}
    (nd : T.Nodup) (lt : T.length=19) (sub : T ⊆ ts)
    (ok : ∀ t ∈ T, fits zs (u::hs) t = true)
    (need : ¬ (∀ t ∈ T, fits zs hs t = true))
    (energy : 70300 ≤ base + u*u + sq T) : one_more base zs ts hs = false := by
  let ps := ts.map fun t => (t,choices zs hs t)
  have pair (t : Int) (ht : t ∈ T) : (t,choices zs hs t) ∈ ps :=
    List.mem_map.mpr ⟨t,sub ht,rfl⟩
  have into : T ⊆ feasible ps u := by
    intro t ht
    refine List.mem_map.mpr ⟨(t,choices zs hs t),List.mem_filter.mpr ⟨pair t ht,?_⟩,rfl⟩
    have ch := column_choice (ok t ht)
    cases e : choices zs hs t with
    | none => rfl
    | some cs =>
      rw [e] at ch
      exact List.contains_iff_mem.mpr (ch.resolve_left (by simp))
  have tried : u ∈ ps.flatMap (fun p => p.2.getD []) := by
    apply Classical.byContradiction
    intro ne
    apply need
    intro t ht
    rcases column_choice (ok t ht) with h|h
    · exact h.2
    · exact (ne (List.mem_flatMap.mpr ⟨_,pair t ht,h⟩)).elim
  have no := retain nd lt into energy
  apply Bool.eq_false_iff.mpr
  intro passed
  have yes := List.all_eq_true.mp passed _ tried
  exact Bool.false_ne_true (no.symm.trans yes)

end Tail
open Tail

theorem Grid.finish_false {Z T R K H : List Int} {p : Int}
    {zs ks rs us : List Nat} {hs : List Int}
    (g : Grid Z T R K H p) (pz : Z.Perm (signs zs)) (pk : K.Perm (0::signs ks))
    (pr : R.Perm (signs rs)) (sub : T ⊆ signs us) (hh : hs ⊆ H) (nh : hs.Nodup)
    (bound : 70300 ≤ 2*sq Z + sq T + sq R + sq K + sq H) :
    finish zs ks rs us hs = false := by
  have inc : T ⊆ positions us := fun _ ht => signed_positions _ (sub ht)
  have z : sq Z = sq (signs zs) := perm_sum (pz.map _)
  have k : sq K = sq (0::signs ks) := perm_sum (pk.map _)
  rw [show sq (0::signs ks) = sq (signs ks) by simp [sq]] at k
  have r : sq R = sq (signs rs) := perm_sum (pr.map _)
  rw [z,k,r] at bound
  obtain ⟨extra,ex⟩ := extraction _ _ nh hh
  have l := ex.length_eq
  rw [g.lh,List.length_append] at l
  have columns (m : List Int) (pm : H.Perm m) : ∀ t ∈ T, fits zs m t = true := by
    refine all_columns pz ?_
    intro x hx t ht
    exact (g.tz x hx t ht).imp (fun hd => pm.subset hd) (fun hs => pm.subset hs)
  unfold finish
  split
  · rename_i test
    have len := beq_iff_eq.mp test
    rw [List.eq_nil_of_length_eq_zero (show extra.length=0 by omega),List.append_nil] at ex
    have e : sq H = sq hs := perm_sum (ex.map _)
    refine retain g.nt g.lt ?_ (by omega)
    intro t ht
    exact List.mem_filter.mpr ⟨inc ht,columns hs ex t ht⟩
  split
  · rename_i test
    have len := beq_iff_eq.mp test
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show extra.length=1 by omega)
    have hp : H.Perm (u::hs) := ex.trans List.perm_append_comm
    have e : sq H = sq (u::hs) := perm_sum (hp.map _)
    rw [show sq (u::hs) = u*u + sq hs by rfl] at e
    exact retain_short g.nt g.lt inc (columns _ hp) (short_cover pz g.nz g.nt g.lz g.lt len)
      (by omega)
  · exact decide_eq_false (by omega)

end Queen75.Nineteen
