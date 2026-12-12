import Queen75.UnequalShiftCheck

namespace Queen75.Unequal.Shift
open Queen75.Large Queen75.Four
set_option maxHeartbeats 3000000

variable {qs : List Cell} {i j : Nat} {p q e k c : Int} {f : Bool} {r u d s l v : List Int}

theorem perm_ok (h : perm l v = true) : l.Perm v := by
  simp only [perm,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.contains_iff_mem] at h
  exact Large.perm_of_subset h.1.1 (fun _ hz => h.2 _ hz) h.1.2

private theorem adjust (l : List Int) (p a : Int) :
    (sub l p).map (fun z => z-a) = sub l (p+a) := by
  simp only [sub,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x _
  omega

private theorem undo (r : List Int) (f : Bool) (a : Int) (sg : e=1 ∨ e= -1) :
    (orient e r).map (coord f e a) =
      (r.map (fun z => negate f (2*z))).map (fun z => z-a) := by
  simp only [orient,List.map_map,Function.comp_def,coord]
  apply List.map_congr_left
  intro x _
  rcases sg with rfl|rfl <;> simp

private theorem recenter (a : Int) (sg : e=1 ∨ e= -1)
    (w : (r.map (fun x => negate f (2*x))).Perm (sub l p)) :
    ((orient e r).map (coord f e a)).Perm (sub l (p+a)) := by
  rw [undo _ _ _ sg,← adjust]
  exact w.map _

theorem axes (w : Placed qs i j p q f r u d s) (h : Pattern r u d s e k c) (t : Bool) :
    (xt f t e k c).Perm (sub (axis (Four.cols qs i)) (p+dx f t e)) ∧
    (yt t e k c).Perm (sub (axis (Four.rows qs j)) (q+dy t e)) := by
  exact ⟨(h.x.symm.map _).trans (recenter (f:=f) _ h.sign w.cols),
    (h.y.symm.map _).trans (recenter (f:=false) _ h.sign w.rows)⟩

private theorem recenter_sub (a : Int) (sg : e=1 ∨ e= -1)
    (w : (r.map (fun x => 2*x)).Perm (sub l p)) (m : v ⊆ orient e r) :
    v.map (coord false e a) ⊆ sub l (p+a) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact (recenter (f:=false) a sg w).subset (List.mem_map.mpr ⟨z,m hz,rfl⟩)

theorem labels (w : Placed qs i j p q f r u d s) (h : Pattern r u d s e k c)
    {t : Bool} (miss : t = true ↔ 8 ∉ orient e d) :
    dt f t e c ⊆ diffAll qs (p+dx f t e) (q+dy t e) ∧
    st f t e c ⊆ sumAll qs (p+dx f t e) (q+dy t e) := by
  have dd : rawD t c ⊆ orient e d := by
    intro z hz
    rcases List.mem_append.mp hz with a|a
    · exact h.dif a
    · cases t with
      | true => simp at a
      | false =>
        have : 8 ∈ orient e d := by simpa using miss.symm
        have : z = 8 := by simpa using a
        subst z
        assumption
  have ss : rawS t c ⊆ orient e s := by
    intro z hz
    rcases List.mem_append.mp hz with a|a
    · exact h.sum a
    · cases t with
      | false => simp at a
      | true => exact h.extra (miss.mp rfl) a
  have pd : ((if f then s else d).map (fun z => 2*z)).Perm (diffAll qs p q) := by
    cases f
    · exact w.diff
    · exact w.sum
  have ps : ((if f then d else s).map (fun z => 2*z)).Perm (sumAll qs p q) := by
    cases f
    · exact w.sum
    · exact w.diff
  have md : (if f then rawS t c else rawD t c) ⊆ orient e (if f then s else d) := by
    cases f
    · exact dd
    · exact ss
  have ms : (if f then rawD t c else rawS t c) ⊆ orient e (if f then d else s) := by
    cases f
    · exact ss
    · exact dd
  unfold diffAll at pd ⊢
  unfold sumAll at ps ⊢
  rw [show q + dy t e - (p+dx f t e) = (q-p)+(dy t e-dx f t e) by omega,
      show q + dy t e + (p+dx f t e) = (q+p)+(dy t e+dx f t e) by omega]
  exact ⟨recenter_sub _ h.sign pd md,recenter_sub _ h.sign ps ms⟩

end Queen75.Unequal.Shift
