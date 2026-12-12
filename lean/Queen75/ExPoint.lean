import Queen75.ExWeight
import Queen75.IntRing

/-! A single capped square weight replaces a separate count of the
outer lines. The boundary intervals are closed. The extra credit at
A = 27 accounts for a possible contact of two intervals at one end. -/
namespace Queen75.Imbalance
variable {A F s t l d r : Int}

private theorem nonneg (z : Int) : 0 ≤ z*z := by rw [← Int.natAbs_mul_self]; omega

private theorem cap_pay (A F s : Int) : pay A F s ≤ 400 ∧ pay A F s ≤ s*s := by
  have := nonneg s
  unfold pay val
  split <;> omega

private theorem sq28 (h : mag l ≤ 28) : l*l ≤ 800 := by
  unfold mag at h
  have p := Int.mul_self_le_mul_self (show 0 ≤ (l.natAbs:Int) by omega) h
  rw [← Int.natCast_mul,Int.natAbs_mul_self] at p
  omega

private theorem hit_cases (ha : 27 ≤ A ∧ A ≤ 36) (hf : 28 ≤ F ∧ F ≤ 38)
    (par : A%2=F%2) (l : Int) :
    (hits4 A F l = 0) ∨
    (hits4 A F l = 1 ∧ (mag l ≤ 28 ∨ A+F-36 ≤ mag l ∧ mag l ≤ A+F)) ∨
    (hits4 A F l = 2 ∧
      (mag l ≤ 18-mag (A-F) ∨ A=27 ∧ mag l = 18+mag (A-F))) := by
  have delta : mag (A-F) ≤ 10 := by unfold mag; omega
  unfold hits4 over mag at *
  split <;> split <;> split <;> split <;> omega

private theorem bound_d (ha : 27 ≤ A ∧ A ≤ 36) (hf : 28 ≤ F ∧ F ≤ 38)
    (par : A%2=F%2) (hd : d=0 ∨ d=earned A F l) :
    d ≤ 1600 ∧
    (800 < d → mag l ≤ 18-mag (A-F)) ∧
    (0 < d → mag l ≤ A+F) ∧
    (0 < d → mag l < A+F-36 → d+l*l ≤ 1600) := by
  rcases hd with rfl|rfl
  · omega
  have n := nonneg l
  have lo : 0 ≤ mag (A-F) := by unfold mag; omega
  have e : 0 ≤ credit A F l := by unfold credit; split <;> split <;> omega
  have dh : mag (A-F) ≤ 10 := by unfold mag; omega
  unfold earned
  rcases hit_cases ha hf par l with z|⟨h,u⟩|⟨h,u|⟨a,b⟩⟩
  · omega
  · have t := @sq28 l
    exact ⟨by omega,by omega,by omega,by intro _ p; have := t (by omega); omega⟩
  · have c : credit A F l ≥ l*l := by
      unfold credit; rw [if_pos (by omega)]; split <;> omega
    omega
  · have c : credit A F l ≥ 800 := by
      unfold credit; rw [if_pos (show A=27 ∧ mag l = 18+mag (A-F) from ⟨a,b⟩)]
      split <;> omega
    have t := sq28 (l:=l) (by omega)
    omega

set_option maxHeartbeats 2000000 in
private theorem outside (hs : 0 < pay A F s) (ht : 0 < pay F A t)
    (par : A%2=F%2) (e : s%2=t%2) :
    (mag (t-s) < A+F-36 ∧ mag (t+s) < A+F-36) ∨
    (A+F < mag (t-s) ∨ A+F < mag (t+s)) ∨
    (18-mag (A-F) < mag (t-s) ∧ 18-mag (A-F) < mag (t+s)) := by
  have ns : ¬band A F s := by intro z; rw [pay,if_pos z] at hs; omega
  have nt : ¬band F A t := by intro z; rw [pay,if_pos z] at ht; omega
  clear hs ht
  unfold band mag at *
  by_cases p : s%2 = A%2
  · have u : (s.natAbs:Int) ≤ A-20 ∨ A+2 ≤ (s.natAbs:Int) := by omega
    have w : (t.natAbs:Int) ≤ F-20 ∨ F+2 ≤ (t.natAbs:Int) := by omega
    clear ns nt
    rcases u with h|h <;> rcases w with k|k <;> omega
  · have u : (s.natAbs:Int) ≤ F-19 ∨ F+1 ≤ (s.natAbs:Int) := by omega
    have w : (t.natAbs:Int) ≤ A-19 ∨ A+1 ≤ (t.natAbs:Int) := by omega
    clear ns nt
    rcases u with h|h <;> rcases w with k|k <;> omega

set_option maxHeartbeats 1500000 in
theorem pointwise (ha : 27 ≤ A ∧ A ≤ 36) (hf : 28 ≤ F ∧ F ≤ 38)
    (par : A%2=F%2) : Pointwise A F := by
  intro s t e d r hd hr
  obtain ⟨u,v,m,n⟩ := bound_d ha hf par hd
  obtain ⟨x,y,i,j⟩ := bound_d ha hf par hr
  obtain ⟨p,q⟩ := cap_pay A F s
  obtain ⟨p',q'⟩ := cap_pay F A t
  have h : (t-s)*(t-s)+(t+s)*(t+s) = 2*(s*s+t*t) := by int_ring
  clear hd hr
  by_cases dp : d ≤ 0
  · omega
  by_cases rp : r ≤ 0
  · omega
  have t1 := m (by omega)
  have t2 := i (by omega)
  by_cases low : mag (t-s) < A+F-36 ∧ mag (t+s) < A+F-36
  · have b := n (by omega) low.1
    have c := j (by omega) low.2
    omega
  have nn : 0 ≤ mag (A-F) := by unfold mag; omega
  have sm : d ≤ 800 ∨ r ≤ 800 := by omega
  by_cases hp : pay A F s ≤ 0
  · omega
  by_cases ht : pay F A t ≤ 0
  · omega
  have a := outside (Int.lt_of_not_ge hp) (Int.lt_of_not_ge ht) par e
  omega
end Queen75.Imbalance
