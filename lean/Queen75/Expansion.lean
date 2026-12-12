import Queen75.ZGrid
import Queen75.Roots

/-!
# Expansion in both lists of diagonal labels

For excess degree r, only the triangle m + n ≤ r contributes.
A term beyond the end of a label list vanishes by the degree of its
characteristic polynomial. No assumptions on r or on the minimum list
length are needed.
-/
namespace Queen75.ZI

private theorem stable_sum (f : Nat → Int) (a b : Nat)
    (hz : ∀ k, min a b < k → f k = 0) :
    ((List.range (a+1)).map f).sum = ((List.range (b+1)).map f).sum := by
  have push (xs : List Nat) (p : Nat) (hp : min a b < p) :
      (xs.map f ++ [p].map f).sum = (xs.map f).sum := by
    induction xs with
    | nil => simp [hz p hp]
    | cons x xs ih =>
      rw [List.map_cons,List.cons_append,List.sum_cons,ih,List.sum_cons]
  have tail (p : Nat) (hp : min a b ≤ p) :
      ((List.range (p+1)).map f).sum = ((List.range (min a b+1)).map f).sum := by
    induction p with
    | zero => rw [show min a b = 0 by omega]
    | succ p ih =>
      by_cases he : min a b = p+1
      · rw [he]
      have prev := ih (by omega)
      rw [List.range_succ,List.map_append,← prev,push _ (p+1) (by omega)]
  exact (tail a (by omega)).trans (tail b (by omega)).symm

/-- Expand the root polynomial inside an arbitrary linear functional.
The bound on high-degree losses is supplied by interpolation. -/
private theorem linear_expansion (L : (Int → Int) → Int)
    (hadd : ∀ f g, L (fun x => f x + g x) = L f + L g)
    (hmul : ∀ (a : Int) f, L (fun x => a * f x) = a * L f)
    (ds : List Int) (r : Nat)
    (low : ∀ k, k+r < ds.length → L (prod (List.replicate k 0)) = 0) :
    L (prod ds) = ((List.range (r+1)).map fun m =>
      E ds m * L (prod (List.replicate (ds.length-m) 0))).sum := by
  refine Eq.trans ?_ (stable_sum _ ds.length r ?_)
  · rw [funext (prod_expand ds)]
    generalize List.range (ds.length+1) = ms
    induction ms with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      simpa only [Int.zero_mul] using hmul 0 (fun _ => 1)
    | cons m ms ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [hadd,hmul,ih,funext (prod_replicate_zero (ds.length-m))]
  · intro k hk
    by_cases out : ds.length < k
    · rw [E_hi ds k out,Int.zero_mul]
    · rw [low _ (by omega),Int.mul_zero]

private theorem one_form (xs ys : List Int) (a z : Int → Int → Int)
    (T : List Int → Int)
    (ht : ∀ l, T l = eval xs (fun x => eval ys (fun y => a x y * prod l (z x y))))
    (ds : List Int) (r : Nat)
    (low : ∀ k, k+r < ds.length → T (List.replicate k 0) = 0) :
    T ds = ((List.range (r+1)).map fun m =>
      E ds m * T (List.replicate (ds.length-m) 0)).sum := by
  let L := fun f : Int → Int => eval xs (fun x => eval ys (fun y => a x y * f (z x y)))
  simp only [ht] at low ⊢
  refine linear_expansion L ?_ ?_ ds r low
  · intro f g
    simp only [L,Int.mul_add,ev_add]
  · intro c f
    unfold L
    rw [← ev_mul]
    apply congrArg (eval xs)
    funext x
    rw [← ev_mul]
    apply congrArg (eval ys)
    funext y
    rw [Int.mul_left_comm]

/-- Triangular expansion at any excess degree. In degree four this
replaces a general test by fifteen tests on zero labels. -/
theorem test_expand {xs ys ds ss : List Int} {i j r : Nat}
    (deg : ds.length + ss.length + i + j + 2 = xs.length + ys.length + r) :
    test xs ys ds ss i j =
      ((List.range (r+1)).map fun m =>
        E ds m * ((List.range (r-m+1)).map fun n =>
          E ss n * test xs ys (List.replicate (ds.length-m) 0)
            (List.replicate (ss.length-n) 0) i j).sum).sum := by
  have first := one_form xs ys (fun x y => x^i * y^j * prod ss (y+x)) (fun x y => y-x)
    (fun l => test xs ys l ss i j) (by
      intro l
      unfold test
      apply congrArg (eval xs)
      funext x
      apply congrArg (eval ys)
      funext y
      dsimp only
      ac_rfl) ds r (by
      intro k hk
      exact test_low _ _ _ _ _ _ (by rw [List.length_replicate]; omega))
  refine first.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  by_cases large : ds.length < m
  · rw [E_hi ds m large,Int.zero_mul,Int.zero_mul]
  apply congrArg (fun t => E ds m * t)
  exact one_form xs ys
    (fun x y => x^i * y^j * prod (List.replicate (ds.length-m) 0) (y-x))
    (fun x y => y+x)
    (fun l => test xs ys (List.replicate (ds.length-m) 0) l i j)
    (fun _ => rfl) ss (r-m) (by
      intro k hk
      exact test_low _ _ _ _ _ _ (by simp only [List.length_replicate]; omega))

end Queen75.ZI
