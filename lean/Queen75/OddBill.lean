import Queen75.OddCert
import Queen75.UnequalRestrictedDef

/-! Three prescribed long diagonal labels and one free label of residue
two modulo four give a lower bound on the four signed charges. -/
namespace Queen75.OddLP
open Queen75.FourthLP (Trial)
open Queen75.Large

private theorem pair_bill {a b x y : Int} (f : Int → Int)
    (h : a ≠ b) (ha : a ∈ [x,y]) (hb : b ∈ [x,y]) :
    f x + f y = f a + f b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with hb|hb
  · exact (h hb.symm).elim
  · rw [hb]
  · rw [hb,Int.add_comm]
  · exact (h hb.symm).elim

private theorem ordered_bill {A : Nat} {e f g h u v K : Int}
    {d s : Int → Int} (ha : 18 < (A:Int)) (odd : (A:Int)%2=1)
    (hv : v=2*(A:Int)-18 ∨ v= -(2*(A:Int)-18))
    (cond : Outer.Limited A (2*(A:Int)-18) u v [e,f] [g,h])
    (bound : ∀ z ∈ [g,h], z.natAbs ≤ 2*(76-A))
    (ck : K ≤ d (2*(A:Int)-18) + d (-(2*(A:Int)-18)) + s v + floorABC A s) :
    K ≤ d e + d f + s g + s h := by
  unfold Outer.Limited at cond
  rw [if_neg (by omega)] at cond
  obtain ⟨a,b,p,z,q,t⟩ := cond
  have ff : floorABC A s ≤ s z := lowest_le s (labelsABC_mem ⟨t,bound z q⟩)
  have eqd := pair_bill d (by omega) a b
  have eqs := pair_bill s (by omega) p q
  omega

set_option maxHeartbeats 1600000 in
theorem restricted_bill {A : Nat} {m n e f g h : Int} (ha : A ∈ oddEnds)
    (sp : Outer.Restricted (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A))
    (c : Trial) (x y : Int) (ck : gain c A m n x y = true) :
    Kcost c A m x y ≤ da c x y e + da c x y f + sa c x y g + sa c x y h := by
  have hA : 18 < (A:Int) ∧ (A:Int)%2=1 := by
    simp only [oddEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  have bd : ∀ z ∈ [e,f], z.natAbs ≤ 2*(76-A) :=
    fun z hz => labs z (List.mem_append_left [g,h] hz)
  have bs : ∀ z ∈ [g,h], z.natAbs ≤ 2*(76-A) :=
    fun z hz => labs z (List.mem_append_right [e,f] hz)
  clear ha labs
  rcases sp with ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ |
    ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩
  · rw [gain,if_pos rfl,viewABC,longABC,if_pos (by omega),decide_eq_true_eq] at ck
    exact ordered_bill (d:=da c x y) (s:=sa c x y) hA.1 hA.2 (by omega) t bs ck
  · rw [gain,if_pos rfl,viewABC,longABC,if_neg (by omega),decide_eq_true_eq] at ck
    exact ordered_bill (d:=da c x y) (s:=sa c x y) hA.1 hA.2 (by omega) t bs ck
  · rw [gain,if_pos rfl,viewABC,longABC,if_pos (by omega),decide_eq_true_eq] at ck
    exact ordered_bill (d:=da c x y) (s:=sa c x y) hA.1 hA.2 (by omega) t bs ck
  · rw [gain,if_pos rfl,viewABC,longABC,if_neg (by omega),decide_eq_true_eq] at ck
    exact ordered_bill (d:=da c x y) (s:=sa c x y) hA.1 hA.2 (by omega) t bs ck
  · rw [gain,if_neg (by omega),viewABC,longABC,if_pos (by omega),decide_eq_true_eq] at ck
    have b := ordered_bill (d:=sa c x y) (s:=da c x y) hA.1 hA.2 (by omega) t bd ck
    omega
  · rw [gain,if_neg (by omega),viewABC,longABC,if_neg (by omega),decide_eq_true_eq] at ck
    have b := ordered_bill (d:=sa c x y) (s:=da c x y) hA.1 hA.2 (by omega) t bd ck
    omega
  · rw [gain,if_neg (by omega),viewABC,longABC,if_pos (by omega),decide_eq_true_eq] at ck
    have b := ordered_bill (d:=sa c x y) (s:=da c x y) hA.1 hA.2 (by omega) t bd ck
    omega
  · rw [gain,if_neg (by omega),viewABC,longABC,if_neg (by omega),decide_eq_true_eq] at ck
    have b := ordered_bill (d:=sa c x y) (s:=da c x y) hA.1 hA.2 (by omega) t bd ck
    omega

end Queen75.OddLP
