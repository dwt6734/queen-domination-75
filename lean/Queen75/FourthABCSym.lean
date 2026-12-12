import Queen75.FourthABCCheck

/-!
# Reflections and transposition for the exceptional charge tests

A reflection of the first coordinate interchanges the diagonal directions.
Reflecting both coordinates negates every label. Transposition negates
only the difference label, and exchanges the two axis thresholds.
-/
namespace Queen75.FourthLP
open Queen75.Large

private theorem view_flip_left (A : Nat) (n : Int) (d s : Int → Int) (K : Int) :
    viewABC A n (negArg d) s K = viewABC A n d s K := by
  simp only [viewABC,floorABC_neg,negArg,Int.neg_neg]
  rw [Int.add_comm (d (-18)) (d 18),
    Int.add_comm (d (-(2*(A:Int)-18))) (d (2*(A:Int)-18))]

private theorem view_flip {A : Nat} {n : Int} (ha : 18 < (A:Int))
    (hn : n=(A:Int) ∨ n=(A:Int)-18)
    (d s : Int → Int) (K : Int) :
    viewABC A (-n) d s K = viewABC A n (negArg d) (negArg s) K := by
  have u : shortABC A (-n) = -shortABC A n := by
    unfold shortABC
    split <;> split <;> omega
  have v : longABC A (-n) = -longABC A n := by
    unfold longABC
    split <;> split <;> omega
  rw [view_flip_left]
  simp only [viewABC,floorABC_neg,u,v,negArg]

private theorem left_d (c : Trial) (x y : Int) : da c (-x) y = sa c x y := by
  funext z
  simp only [da,sa,trim,penalty,Int.natAbs_neg,
    show (y-z).natAbs = (z-y).natAbs by omega,show -x+z=z-x by omega]

private theorem left_s (c : Trial) (x y : Int) : sa c (-x) y = da c x y := by
  funext z
  simp only [da,sa,trim,penalty,Int.natAbs_neg,
    show (y-z).natAbs = (z-y).natAbs by omega,show z- -x=x+z by omega]

private theorem both_d (c : Trial) (x y : Int) : da c (-x) (-y) = negArg (da c x y) := by
  funext z
  simp only [negArg,da,trim,penalty,Int.natAbs_neg,
    show (-y-z).natAbs = (y- -z).natAbs by omega,show (-x+z).natAbs = (x+ -z).natAbs by omega]

private theorem both_s (c : Trial) (x y : Int) : sa c (-x) (-y) = negArg (sa c x y) := by
  funext z
  simp only [negArg,sa,trim,penalty,Int.natAbs_neg,
    show (z- -y).natAbs = (-z-y).natAbs by omega,show (z- -x).natAbs = (-z-x).natAbs by omega]

private theorem flip_x {n : Int} (hn : n ≠ 0) (c : Trial) (A : Nat) (x y : Int) :
    gain c A (-n) n x y = gain c A n n (-x) y := by
  rw [gain_view,gain_view,if_neg (show -n ≠ n by omega),if_pos rfl,left_d,left_s]
  simp only [Kcost,inner,Int.natAbs_neg]

private theorem flip_xy {A : Nat} {n : Int} (ha : 18 < (A:Int))
    (hn : n=(A:Int) ∨ n=(A:Int)-18) (c : Trial) (x y : Int) :
    gain c A (-n) (-n) x y = gain c A n n (-x) (-y) := by
  rw [gain_view,gain_view,if_pos rfl,if_pos rfl,both_d,both_s,view_flip ha hn]
  simp only [Kcost,inner,Int.natAbs_neg]

theorem normalize {A : Nat} {m n x y : Int}
    (ha : A ∈ bandEnds) (om : n.natAbs=A ∨ n.natAbs=A-18)
    (eq : m=n ∨ m= -n) (c : Trial) :
    gain c A m n x y =
      gain c A n.natAbs n.natAbs (if m<0 then -x else x) (if n<0 then -y else y) := by
  have h : 18 < (A:Int) := by
    simp only [bandEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  have p : (n.natAbs:Int) = (A:Int) ∨ (n.natAbs:Int) = (A:Int)-18 := by omega
  rcases eq with hm|hm <;> subst m
  · by_cases hn : n < 0
    · rw [if_pos hn,if_pos hn,← flip_xy h p,show -(n.natAbs:Int) = n by omega]
    · rw [if_neg hn,if_neg hn,show (n.natAbs:Int) = n by omega]
  · rw [flip_x (show n ≠ 0 by omega)]
    by_cases hn : n < 0
    · rw [if_neg (show ¬ -n<0 by omega),if_pos hn]
      have t := flip_xy h p c (-x) y
      rw [show -(n.natAbs:Int) = n by omega,Int.neg_neg] at t
      exact t
    · rw [if_pos (show -n<0 by omega),if_neg hn,show (n.natAbs:Int) = n by omega]

def swap (c : Trial) : Trial := {c with ht := c.hr, hr := c.ht}

theorem valid_swap {c : Trial} {a : Nat} (h : valid c a = true) :
    valid (swap c) a = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩,h.1.2⟩,h.2⟩

private theorem swap_u (c : Trial) : (swap c).u = c.u := rfl
private theorem swap_f (c : Trial) : (swap c).f = c.f := rfl
private theorem swap_deficit (c : Trial) : (swap c).deficit = c.deficit := rfl
private theorem swap_ht (c : Trial) : (swap c).ht = c.hr := rfl
private theorem swap_hr (c : Trial) : (swap c).hr = c.ht := rfl

private theorem swap_d (c : Trial) (x y : Int) :
    da (swap c) y x = negArg (da c x y) := by
  funext z
  simp only [swap_u,swap_deficit,swap_ht,swap_hr,da,negArg,Int.natAbs_neg,show x+ -z = x-z by omega,show y- -z = y+z by omega]
  omega

private theorem swap_s (c : Trial) (x y : Int) :
    sa (swap c) y x = sa c x y := by
  funext z
  simp only [swap_u,swap_deficit,swap_ht,swap_hr,sa]
  omega

theorem gain_swap (c : Trial) (A : Nat) (m x y : Int) :
    gain (swap c) A m m y x = gain c A m m x y := by
  rw [gain_view,gain_view,if_pos rfl,if_pos rfl,swap_d,swap_s,view_flip_left]
  have k : Kcost (swap c) A m y x = Kcost c A m x y := by
    simp only [Kcost,swap_u,swap_f,swap_deficit,swap_ht,swap_hr,
      show (swap c).ws = c.ws from rfl,show (swap c).cost = c.cost from rfl]
    omega
  rw [k]

end Queen75.FourthLP
