import Queen75.Rect39Model
import Queen75.Rect39Check

/-!
# The repeated-column obstruction

In centred coordinates the total energy determines the squared
difference of the two repeated column occurrences. Completing
squares first bounds the row offset and the progression step.
Only a small test of integer scalars is then required.
-/
namespace Queen75.Rect39
open Queen75.Even (sq)
set_option maxHeartbeats 3000000

private theorem sq_le {x y : Int} (l : -y ≤ x) (r : x ≤ y) : x*x ≤ y*y := by
  have m := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  rw [show (y-x)*(y+x)=y*y-x*x by int_ring] at m
  omega

private theorem sq_lt {x y : Int} (p : 0 ≤ y) (h : x*x < y*y) : -y < x ∧ x < y := by
  have n : ¬x≤ -y := fun z => by
    have k := Int.mul_self_le_mul_self p (show y ≤ -x by omega)
    rw [Int.neg_mul_neg] at k
    omega
  have m : ¬y≤x := fun z => by have := Int.mul_self_le_mul_self p z; omega
  omega

private theorem fail {A C d a t p q : Int} (m : reject A C d a t = true)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (s : p+q = 77*a+2*(A-C)+75*t) (e : delta A C d a t = (p-q)*(p-q)) : False := by
  have l : (p-q)*(p-q) ≤ (74+(p+q))*(74+(p+q)) := sq_le (by omega) (by omega)
  have r : (p-q)*(p-q) ≤ (74-(p+q))*(74-(p+q)) := sq_le (by omega) (by omega)
  have := nonneg (p-q)
  simp only [reject,Bool.or_eq_true,decide_eq_true_eq,← s,e] at m
  rcases m with h|h
  · omega
  have bad := of_decide_eq_true (List.all_eq_true.mp h (p-q).natAbs
    (List.mem_range.mpr (by omega)))
  apply bad
  rw [← Int.natCast_mul,Int.natAbs_mul_self]

private theorem checked {A C d a t p q : Int} (hd : 1 ≤ d ∧ d ≤ 4)
    (hc : -37 ≤ C ∧ C ≤ 37) (ht : -4 ≤ t ∧ t ≤ 4)
    (ha : A-C = 19*d ∨ A+C = 19*d)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (s : p+q = 77*a+2*(A-C)+75*t) (e : delta A C d a t = (p-q)*(p-q)) : False := by
  have ok : level d = true := by
    rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl
    · exact check1
    · exact check2
    · exact check3
    · exact check4
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok (C+37).toNat
    (List.mem_range.mpr (by omega))) (t+4).toNat (List.mem_range.mpr (by omega))
  simp only [show ((C+37).toNat:Int)-37=C by omega,
    show ((t+4).toNat:Int)-4=t by omega,Bool.and_eq_true] at h
  have o : offsets A C d t = true := by
    rcases ha with ha|ha
    · rw [show A=19*d+C by omega]; exact h.1
    · rw [show A=19*d-C by omega]; exact h.2
  simp only [offsets,Bool.and_eq_true] at o
  apply fail _ hp hq s e
  rcases (show a=(-(2*(A-C)+75*t))/77 ∨ a=(-(2*(A-C)+75*t))/77+1 by omega) with m|m
  · rw [m]; exact o.1
  · rw [m]; exact o.2

private theorem bound {A C d a t p q u : Int}
    (ac : -18 ≤ a ∧ a ≤ 18) (hc : -37 ≤ C ∧ C ≤ 37)
    (ha : A-C = 19*d ∨ A+C = 19*d)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (eq : 37*A*A + 39*C*C - 342*d*d + u*u + (C-75*t)*(C-75*t) =
      70300 + 75*(a*a+t*t)+(p-a)*(p-a)+(q-a)*(q-a)) :
    (-4 ≤ t ∧ t ≤ 4) ∧ (-4 ≤ d ∧ d ≤ 4) := by
  have z : 342*(d*d) ≤ 2*(A*A)+2*(C*C) := by
    have nn := nonneg d
    rcases ha with h|h
    · have r : 361*(d*d) + (A+C)*(A+C) = 2*(A*A)+2*(C*C) := by
        rw [show 361*(d*d)=(19*d)*(19*d) by int_ring,←h]; int_ring
      have := nonneg (A+C)
      omega
    · have r : 361*(d*d) + (A-C)*(A-C) = 2*(A*A)+2*(C*C) := by
        rw [show 361*(d*d)=(19*d)*(19*d) by int_ring,←h]; int_ring
      have := nonneg (A-C)
      omega
  have ba := sq_le ac.1 ac.2
  have bp := sq_le (x:=p-a) (y:=55) (by omega) (by omega)
  have bq := sq_le (x:=q-a) (y:=55) (by omega) (by omega)
  have ch : 39*(C*C) + (C-75*t)*(C-75*t) =
      15*(C*C) + (5*C-15*t)*(5*C-15*t) + 5400*(t*t) := by int_ring
  simp only [Int.mul_assoc] at eq
  have := nonneg (5*C-15*t)
  have := nonneg u
  have := nonneg A
  have := nonneg C
  have := nonneg t
  have h : 35*(A*A) + 5325*(t*t) ≤ 100650 := by omega
  have := sq_lt (x:=A) (y:=54) (by decide) (by omega)
  have := sq_lt (x:=t) (y:=5) (by decide) (by omega)
  omega

theorem no_scalars {A C d a t p q u : Int}
    (ac : -18 ≤ a ∧ a ≤ 18) (hc : -37 ≤ C ∧ C ≤ 37)
    (ha : A-C = 19*d ∨ A+C = 19*d) (nz : d ≠ 0)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (su : p+q = 77*a+A+u) (uv : u=A-2*C+75*t)
    (eq : 37*A*A + 39*C*C - 342*d*d + u*u + (C-75*t)*(C-75*t) =
      70300 + 75*(a*a+t*t)+(p-a)*(p-a)+(q-a)*(q-a)) : False := by
  obtain ⟨ht,hd⟩ := bound ac hc ha hp hq eq
  have e : delta A C d a t = (p-q)*(p-q) := by
    unfold delta
    dsimp only
    rw [show A-C-(C-75*t)=u by omega,eq,show 75*a+A+u=p+q-2*a by omega]
    int_ring
  by_cases h : 0 < d
  · exact checked (by omega) hc ht ha hp hq (by omega) e
  have en : delta (-A) (-C) (-d) (-a) (-t) = (-p- -q)*(-p- -q) := by
    calc
      _ = delta A C d a t := by unfold delta; dsimp only; int_ring
      _ = _ := by rw [e]; int_ring
  exact checked (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) en

end Queen75.Rect39
