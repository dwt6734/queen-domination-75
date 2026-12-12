import Queen75.Transform
import Queen75.Binom

/-!
Part I.1. A divided difference evaluates the covering polynomial multiplied
by a monomial. Instead of expanding a list of coefficients, retain the
pieces that can contribute through two degrees above the vanishing range.
The offset k is the x-exponent sought, after subtracting that monomial.
-/
namespace Queen75.Interp
def Xs (xs : List Nat) := (xs.map fun x : Nat => (x : Int)).sum
def U (qs : List Cell) := (qs.map fun q => (q.1 : Int)).sum
def V (qs : List Cell) := (qs.map fun q => (q.2 : Int)).sum
def W (qs : List Cell) := (qs.map fun q => (q.1 : Int) * (q.2 : Int)).sum
def dx (qs : List Cell) (k : Int) := U qs * K (qs.length-1) k
def dy (qs : List Cell) (k : Int) := V qs * K (qs.length-1) k
def mix (qs : List Cell) (k : Int) := (U qs * V qs - W qs) * K (qs.length-2) k

private theorem dx_cons (q : Cell) (qs : List Cell) (k : Int) :
    dx (q::qs) k = (q.1:Int) * K qs.length k + (dx qs (k-2) - dx qs k) := by
  cases qs with
  | nil => simp [dx,U]
  | cons r rs =>
    simp only [dx,U,List.map_cons,List.sum_cons,List.length_cons,Nat.add_sub_cancel]
    rw [Int.add_mul, K_succ]; simp only [Int.mul_sub]

private theorem dy_cons (q : Cell) (qs : List Cell) (k : Int) :
    dy (q::qs) k = (q.2:Int) * K qs.length k + (dy qs (k-2) - dy qs k) := by
  cases qs with
  | nil => simp [dy,V]
  | cons r rs =>
    simp only [dy,V,List.map_cons,List.sum_cons,List.length_cons,Nat.add_sub_cancel]
    rw [Int.add_mul, K_succ]; simp only [Int.mul_sub]

private theorem mix_cons (q : Cell) (qs : List Cell) (k : Int) :
    mix (q::qs) k = (q.1:Int)*dy qs k + (q.2:Int)*dx qs k +
      (mix qs (k-2) - mix qs k) := by
  have m : U (q::qs) * V (q::qs) - W (q::qs) =
      (q.1:Int)*V qs + (q.2:Int)*U qs + (U qs*V qs-W qs) := by
    simp only [U,V,W,List.map_cons,List.sum_cons,Int.add_mul,Int.mul_add,Int.mul_comm]
    omega
  unfold mix dx dy
  rw [m, List.length_cons,show qs.length+1-2 = qs.length-1 by omega, Int.add_mul,
      Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have e : (U qs * V qs - W qs) * K (qs.length-1) k =
      (U qs * V qs - W qs) * K (qs.length-2) (k-2) -
      (U qs * V qs - W qs) * K (qs.length-2) k := by
    by_cases h : 2 ≤ qs.length
    · rw [show qs.length-1 = qs.length-2+1 by omega, K_succ, Int.mul_sub]
    · have z : U qs * V qs - W qs = 0 := by
        rcases qs with _|⟨a,_|⟨b,t⟩⟩ <;> simp [U,V,W] at *
      rw [z];simp
  rw [e]

theorem T_low (xs ys : List Nat) (qs : List Cell) (i j : Nat)
    (h : 2*qs.length+i+j+2 < xs.length+ys.length) :
    T xs ys qs i j = 0 := by
  induction qs generalizing i j with
  | nil =>
    rw [T_nil]
    simp only [List.length_nil] at h
    rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt, Int.zero_mul]
    · rw [ev_low lt, Int.mul_zero]
  | cons q qs ih =>
    rw [List.length_cons] at h
    rw [T_cons, ih (i+2) j (by omega), ih i (j+2) (by omega),
       ih (i+1) j (by omega), ih i (j+1) (by omega), ih i j (by omega)]
    simp

theorem T_top (xs ys : List Nat) (qs : List Cell) (i j : Nat) (k : Int)
    (h : 2*qs.length+i+j+2 = xs.length+ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    T xs ys qs i j = wt xs * wt ys * K qs.length k := by
  induction qs generalizing i j k with
  | nil =>
    rw [T_nil, List.length_nil, K_zero]
    simp only [List.length_nil] at h
    by_cases z : k = 0
    · rw [if_pos z, Int.mul_one, ev_top (show i+1 = xs.length by omega),
          ev_top (show j+1 = ys.length by omega)]
    rw [if_neg z, Int.mul_zero]
    rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt, Int.zero_mul]
    · rw [ev_low lt, Int.mul_zero]
  | cons q qs ih =>
    rw [List.length_cons] at h
    rw [T_cons, ih (i+2) j (k-2) (by omega) (by omega), ih i (j+2) k (by omega) hk,
       T_low _ _ _ (i+1) j (by omega), T_low _ _ _ i (j+1) (by omega),
       T_low _ _ _ i j (by omega),List.length_cons,K_succ, Int.mul_sub]
    simp

private theorem T_one_base (xs ys : List Nat) (i j : Nat) (k : Int)
    (h : i+j+1 = xs.length+ys.length) (hk : k + i + 1 = (xs.length:Int))
    (px : 0 < xs.length) (py : 0 < ys.length) :
    T xs ys [] i j = wt xs * wt ys *
      (Xs xs * K 0 (k+1) + Xs ys * K 0 k) := by
  rw [T_nil, K_zero, K_zero]
  by_cases z : k+1 = 0
  · rw [if_pos z, if_neg (show k ≠ 0 by omega),
        ev_next (show i = xs.length by omega) px, ev_top (show j+1 = ys.length by omega)]
    simp [Xs, Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  by_cases y : k = 0
  · rw [if_neg z, if_pos y, ev_top (show i+1 = xs.length by omega),
        ev_next (show j = ys.length by omega) py]
    simp [Xs,Int.mul_assoc]
  rw [if_neg z,if_neg y]
  rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
  · rw [ev_low lt]; simp
  · rw [ev_low lt]; simp

theorem T_one_x (xs ys : List Nat) (qs : List Cell) (i j : Nat) (k : Int)
    (h : 2*qs.length+i+j+1 = xs.length+ys.length)
    (hk : k + i + 1 = (xs.length:Int)) (odd : k%2 = 1)
    (px : 0 < xs.length) (py : 0 < ys.length) :
    T xs ys qs i j = wt xs * wt ys *
      (Xs xs * K qs.length (k+1) - 2 * dx qs (k-1)) := by
  induction qs generalizing i j k with
  | nil =>
    simp only [List.length_nil] at h
    rw [T_one_base xs ys i j k (by omega) hk px py,K_odd 0 k odd]
    simp [dx,U]
  | cons q qs ih =>
    rw [List.length_cons] at h
    rw [T_cons, ih (i+2) j (k-2) (by omega) (by omega) (by omega),
      ih i (j+2) k (by omega) hk odd,
      T_top _ _ _ (i+1) j (k-1) (by omega) (by omega),
      T_top _ _ _ i (j+1) k (by omega) hk, K_odd _ k odd,
      T_low _ _ _ i j (by omega),List.length_cons,K_succ,dx_cons,
      show k-2+1 = k-1 by omega,show k+1-2=k-1 by omega,
      show k-2-1=k-1-2 by omega]
    simp only [Int.mul_zero, Int.mul_sub,Int.mul_add,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm,Int.sub_mul,Int.add_mul]
    omega

theorem T_one_y (xs ys : List Nat) (qs : List Cell) (i j : Nat) (k : Int)
    (h : 2*qs.length+i+j+1 = xs.length+ys.length)
    (hk : k + i + 1 = (xs.length:Int)) (even : k%2 = 0)
    (px : 0 < xs.length) (py : 0 < ys.length) :
    T xs ys qs i j = wt xs * wt ys *
      (Xs ys * K qs.length k + 2 * dy qs k) := by
  induction qs generalizing i j k with
  | nil =>
    simp only [List.length_nil] at h
    rw [T_one_base xs ys i j k (by omega) hk px py,
        K_odd 0 (k+1) (by omega)]
    simp [dy,V]
  | cons q qs ih =>
    rw [List.length_cons] at h
    rw [T_cons, ih (i+2) j (k-2) (by omega) (by omega) (by omega),
      ih i (j+2) k (by omega) hk even,
      T_top _ _ _ (i+1) j (k-1) (by omega) (by omega),
      T_top _ _ _ i (j+1) k (by omega) hk,K_odd _ (k-1) (by omega),
      T_low _ _ _ i j (by omega),List.length_cons,K_succ,dy_cons]
    simp only [Int.mul_zero, Int.mul_sub,Int.mul_add,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm,Int.sub_mul,Int.add_mul]
    omega

private theorem twice_twice (a : Int) : (2:Int) * (2 * a) = 4 * a := by omega

set_option maxHeartbeats 800000 in
theorem T_two (xs ys : List Nat) (qs : List Cell) (i j : Nat) (k : Int)
    (h : 2*qs.length+i+j = xs.length+ys.length)
    (hk : k + i + 1 = (xs.length:Int)) (odd : k%2 = 1)
    (px : 0 < xs.length) (py : 0 < ys.length) :
    T xs ys qs i j = wt xs * wt ys *
      (Xs xs * Xs ys * K qs.length (k+1) - 2 * Xs ys * dx qs (k-1) +
         2 * Xs xs * dy qs (k+1) - 4 * mix qs (k-1)) := by
  induction qs generalizing i j k with
  | nil =>
    rw [T_nil]
    simp only [List.length_nil] at h
    by_cases hz : k+1 = 0
    · rw [ev_next (show i=xs.length by omega) px, ev_next (show j=ys.length by omega) py]
      simp [dx,dy,U,V,W,mix,K_zero,hz,Xs,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt]; simp [dx,dy,U,V,W,mix,K_zero,hz]
    · rw [ev_low lt]; simp [dx,dy,U,V,W,mix,K_zero,hz]
  | cons q qs ih =>
    rw [List.length_cons] at h
    rw [T_cons, ih (i+2) j (k-2) (by omega) (by omega) (by omega),
      ih i (j+2) k (by omega) hk odd,
      T_one_y _ _ _ (i+1) j (k-1) (by omega) (by omega) (by omega) px py,
      T_one_x _ _ _ i (j+1) k (by omega) hk odd px py,
      T_top _ _ _ i j k (by omega) hk, K_odd _ k odd,
      List.length_cons,K_succ,dx_cons,dy_cons,mix_cons,
      show k-2+1 = k-1 by omega,show k+1-2=k-1 by omega,
      show k-2-1=k-1-2 by omega]
    simp only [Int.mul_zero,Int.zero_mul, Int.mul_sub,Int.mul_add,Int.mul_assoc,
      twice_twice,Int.mul_comm,Int.mul_left_comm,Int.sub_mul,Int.add_mul]
    omega

end Queen75.Interp
