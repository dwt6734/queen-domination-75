import Queen75.ExWeight
import Queen75.ExShape

/-!
I.8. Energy of the 18 queens and the credit for distinct even labels.
The extra allowance at A = 27 applies only to two possible end labels.
-/
namespace Queen75.Imbalance
open Queen75.Spacing
open Queen75.Even (sq perm_sum extraction)
variable {qs : List Cell} {a b A F : Int}

private theorem sq_nonnegative (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

private theorem tot_pay_le (A F : Int) (xs : List Int) :
    tot (pay A F) xs ≤ sq xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have h : pay A F x ≤ x*x := by
      unfold pay val
      split
      · exact sq_nonnegative x
      · exact Int.min_le_left _ _
    simp only [tot,sq,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem label_energy (ps : List Pt) :
    sq (D ps) + sq (S ps) = 2 * (sq (ps.map Prod.fst) + sq (ps.map Prod.snd)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sq,D,S,List.map_cons,List.sum_cons,Int.sub_mul,Int.mul_sub,Int.add_mul,
      Int.mul_add] at ih ⊢
    omega

private theorem label_sq {ks ls : List Int} (nd : ks.Nodup) (sub : ks ⊆ ls)
    (same : ks.length = ls.length) : sq ls = sq ks := by
  obtain ⟨r,perm⟩ := extraction _ _ nd sub
  have he := perm.length_eq
  rw [List.length_append] at he
  rw [List.eq_nil_of_length_eq_zero (show r.length = 0 by omega),List.append_nil] at perm
  exact perm_sum (perm.map _)

/-- Each direction lists the same 18 labels without repetition.
The parallelogram identity gives the full coordinate energy. -/
theorem Shape.red_energy (h : Shape qs a b A F 1) :
    sq ((red qs a b).map Prod.fst) + sq ((red qs a b).map Prod.snd) = 1938 := by
  have kd : K qs a b ⊆ D (red qs a b) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hm : move (37+a) (37+b) q ∈ red qs a b := List.mem_map.mpr ⟨q,hq,rfl⟩
    exact List.mem_map.mpr ⟨_,hm,by simp only [move,shift]; omega⟩
  have ks : K qs a b ⊆ S (red qs a b) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,hp,rfl⟩ := List.mem_map.mp ((h.common.first.same _).mp ht)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hm : move (37+a) (37+b) q ∈ red qs a b := List.mem_map.mpr ⟨q,hq,rfl⟩
    exact List.mem_map.mpr ⟨_,hm,by simp only [move,shift]; omega⟩
  have kr : (red qs a b).length = 18 := by
    rw [red,List.length_map]
    exact h.common.first.profile.1
  have kl := h.common.kLen
  have hub : sq (K qs a b) = 1938 := by
    have hp := h.left.labels
    rw [kl,show A-(A-1) = 1 by omega] at hp
    exact (show sq _ = sq _ from perm_sum (hp.map (fun z => z*z))).trans (by decide +kernel)
  have e := label_energy (red qs a b)
  rw [label_sq h.left.nd kd (by rw [kl,D,List.length_map,kr]),
    label_sq h.left.nd ks (by rw [kl,S,List.length_map,kr]),hub] at e
  omega

theorem Shape.red_charge (h : Shape qs a b A F 1) : charge A F (red qs a b) ≤ 1938 := by
  unfold charge
  rw [← h.red_energy]
  exact Int.add_le_add (tot_pay_le _ _ _) (tot_pay_le _ _ _)

theorem Shape.blue_facts (h : Shape qs a b A F 1) :
    (blue qs a b).length = 20 ∧ ∀ p ∈ blue qs a b, p.1%2 = p.2%2 := by
  constructor
  · rw [blue,List.length_map]
    exact h.common.first.profile.2.1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have := h.common.opposite
    have e := beq_iff_eq.mp (List.mem_filter.mp hq).2
    simp only [move,shift,squareSum] at e ⊢
    omega

private theorem total_append (f : Int → Int) (l r : List Int) :
    tot f (l ++ r) = tot f l + tot f r := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem total_nonneg {f : Int → Int} (hf : ∀ x, 0 ≤ f x) (xs : List Int) :
    0 ≤ tot f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    have := hf x
    omega

private theorem total_filter (p : Int → Prop) [DecidablePred p] (f : Int → Int)
    (xs : List Int) :
    tot (fun x => if p x then f x else 0) xs =
    tot f (xs.filter fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold tot at *
    by_cases hx : p x <;> simp [List.filter_cons,hx,ih]

private theorem total_mask (p : Int → Prop) [DecidablePred p] (f : Int → Int)
    (hf : ∀ x, 0 ≤ f x) {xs : List Int} (hx : xs.Nodup) (pool : List Int)
    (sub : ∀ x ∈ xs, p x → x ∈ pool) :
    tot (fun x => if p x then f x else 0) xs ≤ tot f pool := by
  let used := xs.filter fun x => decide (p x)
  have nd : used.Nodup := hx.sublist List.filter_sublist
  have incl : used ⊆ pool := by
    intro x hx
    obtain ⟨m,v⟩ := List.mem_filter.mp hx
    exact sub _ m (of_decide_eq_true v)
  obtain ⟨r,perm⟩ := extraction _ _ nd incl
  have hp : tot f pool = tot f (used ++ r) := perm_sum (perm.map f)
  rw [total_filter,hp,total_append]
  change tot f used ≤ tot f used + tot f r
  have := total_nonneg hf r
  omega

private theorem total_credit (A F : Int) (xs : List Int) :
    tot (credit A F) xs =
    tot (fun x => if mag x ≤ 18 then x*x else 0) xs +
    tot (fun x => if A=27 ∧ mag x = 18+mag (A-F) then 800 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,credit,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Bound credit in one direction. Even labels of magnitude at most 18
contribute at most the sum of their squares. When A = 27 two additional
credits cover the endpoints even if the ordinary interval also meets them. -/
theorem allowance_bound (A F : Int) (l : List Int) (ev : ∀ x ∈ l, x%2=0) :
    allowance A F l ≤ 2280 + (if A=27 then 1600 else 0) := by
  have basic : tot (fun x => if mag x ≤ 18 then x*x else 0) (distinct l) ≤ 2280 := by
    let pool := (List.range 19).map (fun i : Nat => 2*(i:Int)-18)
    have lim : tot (fun x => x*x) pool = 2280 := by decide +kernel
    rw [← lim]
    apply total_mask (fun x => mag x ≤ 18) _ sq_nonnegative (nd_distinct _)
    intro x hx h
    have := ev _ (mem_distinct.mp hx)
    unfold mag at h
    exact List.mem_map.mpr ⟨((x+18)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  have extra : tot (fun x => if A=27 ∧ mag x = 18+mag (A-F) then 800 else 0)
      (distinct l) ≤ (if A=27 then 1600 else 0) := by
    let endpt := 18+mag (A-F)
    let pool := if A=27 then [endpt,-endpt] else []
    have lim : tot (fun _ => 800) pool = (if A=27 then 1600 else 0) := by
      unfold pool
      split <;> rfl
    rw [← lim]
    apply total_mask (fun x => A=27 ∧ mag x = 18+mag (A-F)) _ (fun _ => by decide)
      (nd_distinct _)
    intro x _ hx
    simp only [pool,if_pos hx.1,List.mem_cons,List.not_mem_nil,or_false,endpt]
    unfold mag at *
    omega
  rw [allowance,total_credit]
  exact Int.add_le_add basic extra

end Queen75.Imbalance
