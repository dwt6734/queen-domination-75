import Queen75.Even

/-!
# Truncated second moments near two centres

The deficit from the constant bound 196 is supported on the union
of two intervals of radius thirteen. After translating to the first
centre, that union lies in [-16,16]. A distinct list can collect the
deficit at most once at each point. The extra occurrence costs at most
one additional deficit of 196.
-/
namespace Queen75.Eq19

def penalty (p q : Int) (x : Nat) : Int :=
  min 196 (min (((x:Int)-p)*((x:Int)-p)) (((x:Int)-q)*((x:Int)-q)))

private def gain (d x : Int) : Int := 196 - min 196 (min (x*x) ((x+d)*(x+d)))

private def box : List Int := (List.range 33).map (fun x : Nat => (x:Int)-16)

private theorem total {d : Int} (c : -3 ≤ d ∧ d ≤ 3) :
    (box.map (gain d)).sum ≤ 4240 ∧ (d=0 → (box.map (gain d)).sum ≤ 3654) := by
  rcases show d= -3 ∨ d= -2 ∨ d= -1 ∨ d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem outside {x : Int} (h : x ≤ -14 ∨ 14 ≤ x) : 196 ≤ x*x := by
  have a : 14 ≤ (x.natAbs:Int) := by omega
  have f := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ (x.natAbs:Int) by omega)
  have g := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ (14:Int) by omega)
  rw [← Int.natAbs_mul_self]
  omega

private theorem limit {d : Int} (c : -3 ≤ d ∧ d ≤ 3) (ys : List Int) (nd : ys.Nodup) :
    (ys.map (gain d)).sum ≤ (box.map (gain d)).sum := by
  let f := fun x : Int => decide (-16 ≤ x ∧ x ≤ 16)
  have trim : (ys.map (gain d)).sum = ((ys.filter f).map (gain d)).sum := by
    clear nd
    induction ys with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
      split
      · rfl
      · rename_i e
        simp only [f,decide_eq_true_eq] at e
        have := outside (x:=x) (by omega)
        have := outside (x:=x+d) (by omega)
        unfold gain
        omega
  have sub : ys.filter f ⊆ box := by
    intro x hx
    have hh : -16 ≤ x ∧ x ≤ 16 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact List.mem_map.mpr ⟨(x+16).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨r,p⟩ := Even.extraction _ _ (nd.sublist List.filter_sublist) sub
  rw [trim,Even.perm_sum (p.map (gain d)),List.map_append]
  have inc (xs : List Int) : xs.sum ≤ (xs ++ r.map (gain d)).sum := by
    induction xs with
    | nil =>
      rw [List.nil_append]
      clear p
      induction r with
      | nil => exact Int.le_refl _
      | cons x xs ih =>
        rw [List.map_cons,List.sum_cons]
        have : 0 ≤ gain d x := by unfold gain; omega
        rw [List.sum_nil] at ih ⊢
        omega
    | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons]; omega
  exact inc _

private theorem exact_sum (p q : Int) (xs : List Nat) :
    (xs.map (penalty p q)).sum +
      ((xs.map (fun x : Nat => (x:Int)-p)).map (gain (p-q))).sum = (xs.length:Int)*196 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    have eq : gain (p-q) ((x:Int)-p) = 196-penalty p q x := by
      unfold gain penalty
      rw [show (x:Int)-p+(p-q) = x-q by omega]
    rw [eq]
    omega

theorem lower {xs ys : List Nat} {u : Nat} {p q : Int}
    (perm : xs.Perm (u::ys)) (nd : ys.Nodup) (len : xs.length=38)
    (close : -3 ≤ p-q ∧ p-q ≤ 3) :
    3012 ≤ (xs.map (penalty p q)).sum ∧ (p=q → 3598 ≤ (xs.map (penalty p q)).sum) := by
  have h := perm.length_eq
  rw [List.length_cons] at h
  have ny : (ys.map (fun x : Nat => (x:Int)-p)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intros; omega)
  have cap := limit close _ ny
  have exactY := exact_sum p q ys
  obtain ⟨base,same⟩ := total close
  have sq (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  have pos : 0 ≤ penalty p q u := by
    have := sq ((u:Int)-p)
    have := sq ((u:Int)-q)
    unfold penalty
    omega
  rw [Even.perm_sum (perm.map (penalty p q)),List.map_cons,List.sum_cons]
  exact ⟨by omega,fun eq => by have := same (by omega); omega⟩

end Queen75.Eq19

