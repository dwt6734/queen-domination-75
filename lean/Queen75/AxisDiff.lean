import Queen75.ZInterp
import Queen75.Roots

/-!
# The first difference of two interpolation functionals

At and below the first possibly unequal elementary coefficient,
we compute the cross-multiplied difference without dividing by a
Vandermonde product. Thus repeated nodes are allowed.
-/
namespace Queen75.ZI

private theorem pow_sum (x : Int) (i j : Nat) : x^i * x^j = x^(i+j) := by
  induction j with
  | zero => rw [Int.pow_zero,Int.mul_one,Nat.add_zero]
  | succ j ih => rw [Int.pow_succ,← Int.mul_assoc,ih,Nat.add_succ,Int.pow_succ]

private theorem eval_sum (xs : List Int) (ms : List Nat) (f : Nat → Int → Int) :
    eval xs (fun x => (ms.map (fun m => f m x)).sum) =
      (ms.map (fun m => eval xs (f m))).sum := by
  induction ms with
  | nil => exact ev_zero (by simp)
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons,ev_add]
    rw [ih]

private theorem shifted_prod (xs : List Int) (x : Int) (i : Nat)
    (hi : xs.length ≤ i) (ms : List Nat) (hm : ∀ m ∈ ms, m ≤ xs.length) :
    (ms.map (fun m => E xs m * x^(i-m))).sum =
      (ms.map (fun m => E xs m * x^(xs.length-m))).sum * x^(i-xs.length) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have h := hm m List.mem_cons_self
    have tail := ih (by intro t ht; exact hm t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons]
    rw [tail,Int.add_mul,Int.mul_assoc,pow_sum,
      show xs.length-m + (i-xs.length) = i-m by omega]

/-- The monic root polynomial times a monomial vanishes on the nodes. -/
private theorem ann (xs : List Int) (i : Nat) (hi : xs.length ≤ i) :
    ((List.range (xs.length+1)).map
      (fun m => E xs m * eval xs (fun x => x^(i-m)))).sum = 0 := by
  have z : eval xs (fun x => ((List.range (xs.length+1)).map
      (fun m => E xs m * x^(i-m))).sum) = 0 := by
    apply ev_zero
    intro x hx
    rw [shifted_prod xs x i hi _ (by
      intro m hm; have := List.mem_range.mp hm; omega),
      ← prod_expand,(prod_zero xs x).mpr hx,Int.zero_mul]
  rw [eval_sum xs _ (fun m x => E xs m * x^(i-m))] at z
  simpa only [ev_mul] using z

private def diffTerm (xs zs : List Int) (i m : Nat) : Int :=
  wt zs * (E xs m * eval xs (fun x => x^(i-m))) -
  wt xs * (E zs m * eval zs (fun x => x^(i-m)))

private theorem cross_sum (a b : Int) (ms : List Nat) (f g : Nat → Int) :
    (ms.map (fun m => a * f m - b * g m)).sum =
      a * (ms.map f).sum - b * (ms.map g).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Int.mul_add,Int.mul_add]
    omega

private theorem ann_diff {xs zs : List Int} {i : Nat}
    (hl : xs.length = zs.length) (hi : xs.length ≤ i) :
    (wt zs * eval xs (fun x => x^i) - wt xs * eval zs (fun x => x^i)) +
      ((List.range' 1 xs.length).map (diffTerm xs zs i)).sum = 0 := by
  have h : ((List.range (xs.length+1)).map (diffTerm xs zs i)).sum = 0 := by
    unfold diffTerm
    rw [cross_sum (wt zs) (wt xs) _
      (fun m => E xs m * eval xs (fun x => x^(i-m)))
      (fun m => E zs m * eval zs (fun x => x^(i-m))),
      ann xs i hi,hl,ann zs i (by omega)]
    simp
  rw [List.range_eq_range',List.range'_succ,List.map_cons,List.sum_cons] at h
  simpa only [diffTerm,E_zero,Nat.sub_zero,Int.one_mul] using h

private theorem isolate {f : Nat → Int} {ms : List Nat} {r : Nat}
    (nd : ms.Nodup) (hz : ∀ m ∈ ms, m ≠ r → f m = 0) :
    (ms.map f).sum = if r ∈ ms then f r else 0 := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih ht (by
      intro n h; exact hz n (List.mem_cons_of_mem _ h))]
    by_cases h : m = r
    · subst m
      simp [hn]
    · rw [hz m List.mem_cons_self h]
      simp [Ne.symm h]

/-- If all elementary coefficients below order r agree, the first
possible difference in the scaled interpolation values comes from
the order-r coefficient alone. -/
theorem eval_diff {xs zs : List Int} {r i : Nat} (hl : xs.length = zs.length)
    (pos : 0 < xs.length) (hr : 0 < r)
    (low : ∀ m, m < r → E xs m = E zs m) (hi : i+1 ≤ xs.length+r) :
    wt zs * eval xs (fun x => x^i) - wt xs * eval zs (fun x => x^i) =
      if i+1 = xs.length+r then wt xs * wt zs * (E zs r - E xs r) else 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h₀ : i+1 < xs.length
    · rw [ev_low h₀,ev_low (xs := zs) (i := i) (by omega),if_neg (by omega)]
      simp
    by_cases h₁ : i+1 = xs.length
    · rw [ev_top h₁,ev_top (h₁.trans hl),if_neg (by omega),Int.mul_comm,Int.sub_self]
    have hn : xs.length ≤ i := by omega
    have hsum := ann_diff hl hn
    -- Lower coefficients cancel by induction. Higher ones multiply
    -- monomials below the interpolation order on both axes.
    have off : ∀ m ∈ List.range' 1 xs.length, m ≠ r → diffTerm xs zs i m = 0 := by
      intro m hm he
      obtain ⟨j,hj,h⟩ := List.mem_range'.mp hm
      simp only [Nat.one_mul] at h
      unfold diffTerm
      by_cases hmr : m < r
      · have prev := ih (i-m) (by omega) (by omega)
        rw [if_neg (by omega)] at prev
        rw [low m hmr,Int.mul_left_comm (wt zs),Int.mul_left_comm (wt xs),
          ← Int.mul_sub,prev,Int.mul_zero]
      · rw [ev_low (xs := xs) (i := i-m) (by omega),
            ev_low (xs := zs) (i := i-m) (by omega)]
        simp
    rw [isolate (List.nodup_range' 1) off] at hsum
    by_cases hnr : r ≤ xs.length
    · have hmem : r ∈ List.range' 1 xs.length :=
        List.mem_range'.mpr ⟨r-1,by omega,by omega⟩
      rw [if_pos hmem] at hsum
      unfold diffTerm at hsum
      by_cases he : i+1 = xs.length+r
      · rw [ev_top (xs := xs) (i := i-r) (by omega),
            ev_top (xs := zs) (i := i-r) (by omega)] at hsum
        rw [if_pos he, Int.mul_sub]
        have ex : wt zs * (E xs r * wt xs) = wt xs * wt zs * E xs r := by ac_rfl
        have ez : wt xs * (E zs r * wt zs) = wt xs * wt zs * E zs r := by ac_rfl
        rw [ex,ez] at hsum
        omega
      · rw [ev_low (xs := xs) (i := i-r) (by omega),
            ev_low (xs := zs) (i := i-r) (by omega)] at hsum
        rw [if_neg he]
        simpa using hsum
    · have hmiss : r ∉ List.range' 1 xs.length := by
        intro hm
        obtain ⟨j,hj,h⟩ := List.mem_range'.mp hm
        simp only [Nat.one_mul] at h
        omega
      rw [if_neg hmiss,Int.add_zero] at hsum
      rw [hsum,E_hi xs r (by omega),E_hi zs r (by omega)]
      simp

end Queen75.ZI
