import Queen75.UnequalRestrictedDef
import Queen75.UnequalShiftCheck

namespace Queen75.Unequal.Shift
open Queen75.Large
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option synthInstance.maxSize 32768

def Core (t : Bool) (A L u v : Int) (d s : List Int) : Prop :=
  (A%2=0 ∧ u ∈ s ∧ v ∈ s) ∨ (A%2=1 ∧ t=true ∧ L ∈ d ∧ -L ∈ d ∧ v ∈ s)

def Acquired (f t : Bool) (A m n : Int) (d s : List Int) : Prop :=
  let B := A-18
  let L := 2*A-18
  (f=true ∧ m=A ∧ n=A ∧ Core t A L (-18) (-L) d s) ∨
  (f=true ∧ m= -A ∧ n= -A ∧ Core t A L 18 L d s) ∨
  (f=true ∧ m=B ∧ n=B ∧ Core t A L 18 (-L) d s) ∨
  (f=true ∧ m= -B ∧ n= -B ∧ Core t A L (-18) L d s) ∨
  (f=false ∧ m= -A ∧ n=A ∧ Core t A L (-18) (-L) s d) ∨
  (f=false ∧ m=A ∧ n= -A ∧ Core t A L 18 L s d) ∨
  (f=false ∧ m= -B ∧ n=B ∧ Core t A L 18 (-L) s d) ∨
  (f=false ∧ m=B ∧ n= -B ∧ Core t A L (-18) L s d)

private instance acq (f t : Bool) (A m n : Int) (d s : List Int) :
    Decidable (Acquired f t A m n d s) := by
  unfold Acquired Core
  infer_instance

def exactTest (f t : Bool) (e k c : Int) :=
  decide (Acquired f t (radius t k c) (xm f t e k c) (ym t e k c)
    (outside (dt f t e c)) (outside (st f t e c)))

def exactBatch (k : Int) :=
  [false,true].all fun f => [false,true].all fun t =>
    [1,-1].all fun e => [k+1,-k-10].all fun c => exactTest f t e k c

theorem acquired (f t : Bool) {e k c : Int} (s : e=1 ∨ e= -1)
    (kl : 2 ≤ k) (ku : k ≤ 8) (ec : c=k+1 ∨ c= -k-10) :
    Acquired f t (radius t k c) (xm f t e k c) (ym t e k c)
      (outside (dt f t e c)) (outside (st f t e c)) := by
  have ok : [2,3,4,5,6,7,8].all exactBatch = true := by decide +kernel
  have a := List.all_eq_true.mp ok k (by simp; omega)
  unfold exactBatch at a
  have hf := List.all_eq_true.mp a f (by cases f <;> decide)
  have ht := List.all_eq_true.mp hf t (by cases t <;> decide)
  have he := List.all_eq_true.mp ht e (by simp; omega)
  exact of_decide_eq_true (List.all_eq_true.mp he c (by simp; omega))

end Queen75.Unequal.Shift
