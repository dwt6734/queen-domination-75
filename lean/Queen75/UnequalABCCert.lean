import Queen75.UnequalRestrictedDef
import Queen75.FourthABCCheck

/-!
# The restricted endpoint test for an even band

After choosing the label orientation, both sum labels are prescribed.
The two difference labels are independently charged at the minimum over
all multiples of four within the allowed range, including zero.
-/
namespace Queen75.FourthLP.Restricted
open Queen75.Large
open Queen75.Double (tot universe55)

private def multiples (f : Int → Int) : Nat → Int
  | 0 => f 0
  | i+1 =>
    let z : Int := 4*((i:Int)+1)
    min (min (f z) (f (-z))) (multiples f i)

private theorem multiples_le (f : Int → Int) (i : Nat) (z : Int)
    (hz : z%4=0) (sz : z.natAbs ≤ 4*i) : multiples f i ≤ f z := by
  induction i with
  | zero =>
    rw [show z=0 by omega]
    exact Int.le_refl _
  | succ i ih =>
    rw [multiples]
    by_cases le : z.natAbs ≤ 4*i
    · exact Int.le_trans (Int.min_le_right _ _) (ih le)
    · apply Int.le_trans (Int.min_le_left _ _)
      rcases (show z = 4*((i:Int)+1) ∨ z = -(4*((i:Int)+1)) by omega) with h|h
      · rw [h]
        exact Int.min_le_left _ _
      · rw [h]
        exact Int.min_le_right _ _

def floorD (A : Nat) (f : Int → Int) : Int := multiples f ((76-A)/2)

private theorem floorD_le {A : Nat} (f : Int → Int) {z : Int} (hz : z%4=0)
    (sz : z.natAbs ≤ 2*(76-A)) : floorD A f ≤ f z :=
  multiples_le f _ z hz (by omega)

theorem floorD_neg (A : Nat) (f : Int → Int) : floorD A (negArg f) = floorD A f := by
  have h (i : Nat) : multiples (negArg f) i = multiples f i := by
    induction i with
    | zero => simp [multiples,negArg]
    | succ i ih =>
      rw [multiples,multiples,ih]
      simp only [negArg,Int.neg_neg]
      omega
  exact h _

private def testD (A : Nat) (u v : Int) (d s : Int → Int) (K : Int) : Bool :=
  decide (K ≤ 2*floorD A d + s u + s v)

def viewD (A : Nat) (n : Int) (d s : Int → Int) (K : Int) : Bool :=
  testD A (shortABC A n) (longABC A n) d s K

def good (A : Nat) (m n : Int) (d s : Int → Int) (K : Int) : Bool :=
  if m=n then viewD A n d s K else viewD A n s d K

def gain (c : Trial) (A : Nat) (m n x y : Int) : Bool :=
  good A m n (da c x y) (sa c x y) (Kcost c A m x y)

theorem gain_view (c : Trial) (A : Nat) (m n x y : Int) :
    gain c A m n x y =
      if m=n then viewD A n (da c x y) (sa c x y) (Kcost c A m x y)
      else viewD A n (sa c x y) (da c x y) (Kcost c A m x y) := rfl

theorem viewD_eq (A : Nat) (n : Int) (d s : Int → Int) (K : Int) :
    viewD A n d s K = decide (K ≤ 2*floorD A d + s (shortABC A n) + s (longABC A n)) := rfl

private theorem pairCost {a b x y : Int} (f : Int → Int)
    (h : a ≠ b) (ha : a ∈ [x,y]) (hb : b ∈ [x,y]) :
    f x + f y = f a + f b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with hb|hb
  · exact (h hb.symm).elim
  · rw [hb]
  · rw [hb,Int.add_comm]
  · exact (h hb.symm).elim

private theorem orientedBound {A : Nat} {L u v e f g h K : Int} {d s : Int → Int}
    (ev : (A:Int)%2=0) (hu : u ≠ v)
    (sp : Outer.Limited (A:Int) L u v [e,f] [g,h])
    (de : e.natAbs ≤ 2*(76-A)) (df : f.natAbs ≤ 2*(76-A))
    (ck : testD A u v d s K = true) :
    K ≤ d e + d f + s g + s h := by
  rw [Outer.Limited,if_pos ev] at sp
  rw [testD,decide_eq_true_eq] at ck
  have := pairCost s hu sp.1 sp.2.1
  have := floorD_le d (sp.2.2 e (by simp)) de
  have := floorD_le d (sp.2.2 f (by simp)) df
  omega

set_option maxHeartbeats 600000 in
theorem bound {A : Nat} {m n e f g h K : Int} {d s : Int → Int}
    (ha : A ∈ bandEnds) (sp : Outer.Restricted (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A))
    (ck : good A m n d s K = true) :
    K ≤ d e + d f + s g + s h := by
  have ae : 18 < (A:Int) ∧ (A:Int)%2=0 := by
    simp only [bandEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  have de := labs e (by simp)
  have df := labs f (by simp)
  have sg := labs g (by simp)
  have sh := labs h (by simp)
  clear ha labs
  unfold good viewD shortABC longABC at ck
  rcases sp with ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ |
    ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩
  all_goals
    split at ck <;> try omega
    all_goals split at ck <;> try omega
    all_goals split at ck <;> try omega
  all_goals
    first
    | exact orientedBound ae.2 (by omega) t de df ck
    | have := orientedBound ae.2 (by omega) t sg sh ck
      omega

theorem gain_ok {A : Nat} {m n e f g h : Int}
    (ha : A ∈ bandEnds) (sp : Outer.Restricted (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z.natAbs ≤ 2*(76-A))
    (c : Trial) (x y : Int) (ck : gain c A m n x y = true) :
    1 + 2*tot c.f universe55 + 38*c.cost + 2*(c.f m.natAbs + (lost c.ws m.natAbs:Int)) -
      (2*tot c.u kernelLabels + 2*tot c.f (Z A) + 18*(c.ht+c.hr) -
        tot (c.deficit c.ht) (inner x y) - tot (c.deficit c.hr) (inner y x)) ≤
      da c x y e + da c x y f + sa c x y g + sa c x y h := by
  exact bound ha sp labs ck

end Queen75.FourthLP.Restricted
