import Queen75.ExBounds
import Queen75.ExWeight

/-!
# A lower bound for the charge in I.8

The capped square has value 400 outside [-19,19]. On each axis the
deficit from 400 is therefore at most 10660. From the resulting sum
of 19340 over all 75 coordinates we discard at most 38 contributions
of 400 from the middle bands. At A = 27 the six middle columns of
magnitudes 9, 11 and 13 save an additional 1658.
-/
namespace Queen75.Imbalance
open Queen75.Spacing

private def deficit (z : Int) := 400 - val z

private theorem deficit_nn (z : Int) : 0 ≤ deficit z := by
  unfold deficit val
  omega

private theorem val_nn (z : Int) : 0 ≤ val z := by
  have hz : 0 ≤ z*z := by rw [← Int.natAbs_mul_self]; omega
  unfold val
  omega

private theorem tot_add (f : Int → Int) (xs ys : List Int) :
    tot f (xs ++ ys) = tot f xs + tot f ys := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem tot_mono {xs ys : List Int} {f : Int → Int} (hf : ∀ z, 0 ≤ f z)
    (nd : xs.Nodup) (sub : xs ⊆ ys) : tot f xs ≤ tot f ys := by
  obtain ⟨u,p⟩ := Even.extraction _ _ nd sub
  have hn : 0 ≤ tot f u := by
    clear p
    induction u with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      change 0 ≤ f x + tot f xs
      have := hf x
      omega
  have ht : tot f ys = tot f (xs ++ u) := Even.perm_sum (p.map f)
  rw [ht,tot_add]
  omega

private theorem balance (xs : List Int) :
    tot val xs + tot deficit xs = 400*(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change val x + tot val xs + ((400-val x) + tot deficit xs) = _
    rw [List.length_cons]
    omega

private def centre19 := (List.range 39).map (fun i : Nat => (i:Int)-19)

private theorem outside {x : Int} (h : x ∉ centre19) : deficit x = 0 := by
  have h' : x ≤ -20 ∨ 20 ≤ x := by
    by_cases hlo : x ≤ -20
    · exact .inl hlo
    by_cases hhi : 20 ≤ x
    · exact .inr hhi
    exact False.elim (h (List.mem_map.mpr ⟨(x+19).toNat,List.mem_range.mpr (by omega),by omega⟩))
  have hn : 0 ≤ (x+20)*(x-20) := by
    rcases h' with hi|lo
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm x 20] at hn
  unfold deficit val
  omega

private theorem deficit_filter (xs : List Int) :
    tot deficit xs = tot deficit (xs.filter fun x => decide (x ∈ centre19)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases h : x ∈ centre19
    · rw [if_pos (by simpa using h)]
      change deficit x + tot deficit xs = deficit x + _
      rw [ih]; rfl
    · rw [if_neg (by simpa using h)]
      change deficit x + tot deficit xs = _
      rw [outside h,Int.zero_add,ih]

private theorem board_val {xs : List Int} (nd : xs.Nodup) (len : xs.length = 75) :
    19340 ≤ tot val xs := by
  have hd := tot_mono deficit_nn
    (nd.sublist (List.filter_sublist (p:=fun x => decide (x ∈ centre19))))
    (ys:=centre19) (fun _ hz => of_decide_eq_true (List.mem_filter.mp hz).2)
  rw [← deficit_filter,show tot deficit centre19 = 10660 by decide +kernel] at hd
  have hb := balance xs
  rw [len] at hb
  omega

private theorem outside_pay (A F : Int) (xs : List Int) :
    tot val (xs.filter fun x => decide (¬ band A F x)) = tot (pay A F) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases h : band A F x
    · rw [if_neg (by simp [h]),ih]
      change _ = pay A F x + _
      rw [pay,if_pos h,Int.zero_add]; rfl
    · rw [if_pos (by simp [h])]
      change val x + tot val (xs.filter fun z => decide (¬ band A F z)) = pay A F x + tot (pay A F) xs
      rw [pay,if_neg h,ih]

/-- The middle list need not consist of genuine board lines. Each
    translated board line outside it must occur among the queens. -/
private theorem axis_pay {ts : List Nat} {a A F : Int} {mid : List Int}
    (len : mid.length = 38)
    (vac : ∀ i ∈ vacant 75 ts, shift (37+a) i ∈ mid)
    (exactBand : ∀ z : Int, band A F z → z ∈ mid) :
    4140 + tot deficit mid ≤ tot (pay A F) (ts.map (shift (37+a))) := by
  let xs := (List.range 75).map (shift (37+a))
  let zs := ts.map (shift (37+a))
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {u v} h => by unfold shift; omega) List.nodup_range
  have sub : xs ⊆ (zs.filter fun z => decide (¬ band A F z)) ++ mid := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    by_cases h : band A F (shift (37+a) i)
    · exact List.mem_append.mpr (.inr (exactBand _ h))
    by_cases ho : i ∈ ts
    · exact List.mem_append.mpr (.inl
        (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,ho,rfl⟩,decide_eq_true h⟩))
    · exact List.mem_append.mpr (.inr
        (vac _ (vacant_mem.mpr ⟨List.mem_range.mp hi,ho⟩)))
  have h := tot_mono val_nn nd sub
  rw [tot_add,outside_pay] at h
  have := board_val nd (by simp [xs])
  have ht := balance mid
  rw [len] at ht
  change _ ≤ tot (pay A F) zs
  omega

variable {qs : List Cell} {a b A F : Int}

private theorem vac_x (i : Nat) (hi : i ∈ vacant 75 (qs.map Prod.fst)) :
    shift (37+a) i ∈ X qs a ++ C qs a := by
  by_cases odd : i%2 = 1
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,
      List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr odd⟩,rfl⟩))
  · exact List.mem_append.mpr (.inr (mem_mirror.mpr (.inl (List.mem_map.mpr ⟨i,
      List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr (show i%2 = 0 by omega)⟩,rfl⟩))))

private theorem vac_y (i : Nat) (hi : i ∈ vacant 75 (qs.map Prod.snd)) :
    shift (37+b) i ∈ Dwide qs b ++ Y qs b := by
  by_cases odd : i%2 = 1
  · have hy : shift 37 i ∈ Y0 qs :=
      List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr odd⟩,rfl⟩
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hy,by unfold shift; omega⟩))
  · have hy : shift 37 i ∈ D0 qs :=
      List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr (show i%2=0 by omega)⟩,rfl⟩
    exact List.mem_append.mpr (.inl (mem_mirror.mpr (.inl
      (List.mem_map.mpr ⟨_,hy,by unfold shift; omega⟩))))

private theorem bonus (h : Shape qs a b A F 1) :
    (if A=27 then 1600 else 0) ≤ tot deficit (X qs a ++ C qs a) := by
  by_cases hA : A=27
  · subst A
    have sub : [9,-9,11,-11,13,-13] ⊆ X qs a ++ C qs a := by
      intro z hz
      apply List.mem_append.mpr
      left
      rw [h.x_iff]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      omega
    have hm := tot_mono deficit_nn (by decide) sub
    rw [show tot deficit [9,-9,11,-11,13,-13] = 1658 by decide +kernel] at hm
    rw [if_pos rfl]
    omega
  · rw [if_neg hA]
    exact tot_mono deficit_nn (List.nodup_nil) (List.nil_subset _)

private theorem charge_parts (qs : List Cell) (a b A F : Int) :
    charge A F (red qs a b) + charge A F (blue qs a b) =
    tot (pay A F) ((qs.map Prod.fst).map (shift (37+a))) +
    tot (pay F A) ((qs.map Prod.snd).map (shift (37+b))) := by
  have split : (colour qs 0 ++ colour qs 1).Perm qs := by
    have e : (fun q => !(squareSum q % 2 == 0)) = (fun q => squareSum q % 2 == 1) := by
      funext q
      rcases (show squareSum q%2=0 ∨ squareSum q%2=1 by omega) with h|h <;> simp [h]
    unfold colour byParity
    rw [← e]
    exact List.filter_append_perm _ _
  have p : (red qs a b ++ blue qs a b).Perm (qs.map (move (37+a) (37+b))) := by
    rw [red,blue,← List.map_append]
    exact split.map _
  have x : tot (pay A F) ((red qs a b ++ blue qs a b).map Prod.fst) =
      tot (pay A F) ((qs.map Prod.fst).map (shift (37+a))) := by
    have px := (p.map Prod.fst).map (pay A F)
    simpa only [tot,List.map_map,Function.comp_def,move] using Even.perm_sum px
  have y : tot (pay F A) ((red qs a b ++ blue qs a b).map Prod.snd) =
      tot (pay F A) ((qs.map Prod.snd).map (shift (37+b))) := by
    have py := (p.map Prod.snd).map (pay F A)
    simpa only [tot,List.map_map,Function.comp_def,move] using Even.perm_sum py
  rw [List.map_append,tot_add] at x y
  unfold charge
  omega

/-- Both translated vacancy axes have a middle band of size 38.
    Accounting for all other lines yields a strict excess over the
    upper estimate, including its correction at A = 27. -/
theorem Shape.charge_lower (h : Shape qs a b A F 1) :
    8280 + (if A=27 then 1600 else 0) ≤
      charge A F (red qs a b) + charge A F (blue qs a b) := by
  have hp := h.parity.2.2
  have hx := axis_pay (A:=A) (F:=F) (ts:=qs.map Prod.fst) (a:=a)
    (mid:=X qs a ++ C qs a) (by rw [List.length_append,h.common.first.xLen,h.common.first.cLen])
    vac_x (by
      intro z hz
      rw [List.mem_append,h.x_iff,h.c_iff]
      unfold band mag at hz
      omega)
  have hy := axis_pay (A:=F) (F:=A) (ts:=qs.map Prod.snd) (a:=b)
    (mid:=Dwide qs b ++ Y qs b) (by rw [List.length_append,h.dl,h.common.yLen])
    vac_y (by
      intro z hz
      rw [List.mem_append,h.d_iff,h.y_iff]
      unfold band mag at hz
      omega)
  have := bonus h
  have hn : 0 ≤ tot deficit (Dwide qs b ++ Y qs b) :=
    tot_mono deficit_nn List.nodup_nil (List.nil_subset _)
  rw [charge_parts]
  omega

end Queen75.Imbalance
