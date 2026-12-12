import Queen75.FourthABCBound
import Queen75.FourthABCDeficit

/-!
# Certificate for exceptional signed diagonal charges

Both orientations range over the signed integers of residue two modulo
four in the allowed interval. The small finite minimum replaces each
undetermined cost, independently of the other free slot.
-/
namespace Queen75.FourthLP
open Queen75.Large
open Queen75.Double (tot universe55)

def da (c : Trial) (x y z : Int) :=
  c.u z.natAbs - penalty (trim (c.deficit c.ht) x) y (y-z)
    - penalty (trim (c.deficit c.hr) y) x (x+z)

def sa (c : Trial) (x y z : Int) :=
  c.u z.natAbs - penalty (trim (c.deficit c.ht) x) y (z-y)
    - penalty (trim (c.deficit c.hr) y) x (z-x)

def Kcost (c : Trial) (A : Nat) (m x y : Int) : Int :=
  1 + 2*tot c.f universe55 + 38*c.cost + 2*(c.f m.natAbs + (lost c.ws m.natAbs:Int)) -
    (2*tot c.u kernelLabels + 2*tot c.f (Z A) + 18*(c.ht+c.hr) -
      tot (c.deficit c.ht) (inner x y) - tot (c.deficit c.hr) (inner y x))

private def labelsABC (A : Nat) : List Int :=
  Radii.signs ((List.range ((76-A+1)/2)).map fun i => 4*i+2)

private theorem labelsABC_mem {A : Nat} {z : Int}
    (h : z%4=2 ∧ z.natAbs ≤ 2*(76-A)) : z ∈ labelsABC A := by
  apply Nineteen.signs_abs.mpr
  exact List.mem_map.mpr ⟨z.natAbs/4,List.mem_range.mpr (by omega),by omega⟩

private def lowest (f : Int → Int) : List Int → Int
  | [] => min (f 2) (f (-2))
  | z::zs => min (f z) (lowest f zs)

private theorem lowest_le (f : Int → Int) {z : Int} {zs : List Int} (hz : z ∈ zs) :
    lowest f zs ≤ f z := by
  induction zs with
  | nil => cases hz
  | cons w ws ih =>
    rw [lowest]
    rcases List.mem_cons.mp hz with rfl|h
    · exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (ih h)

def gain (c : Trial) (A : Nat) (m n x y : Int) : Bool :=
  let d := da c x y
  let s := sa c x y
  let zs := labelsABC A
  good A m n d s (lowest d zs) (lowest s zs) (Kcost c A m x y)

theorem gain_ok {A : Nat} {m n e f g h : Int}
    (ha : A ∈ bandEnds) (sp : Outer.Special (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z%4=2 ∧ z.natAbs ≤ 2*(76-A))
    (c : Trial) (x y : Int) (ck : gain c A m n x y = true) :
    1 + 2*tot c.f universe55 + 38*c.cost + 2*(c.f m.natAbs + (lost c.ws m.natAbs:Int)) -
      (2*tot c.u kernelLabels + 2*tot c.f (Z A) + 18*(c.ht+c.hr) -
        tot (c.deficit c.ht) (inner x y) - tot (c.deficit c.hr) (inner y x)) ≤
      da c x y e + da c x y f + sa c x y g + sa c x y h := by
  exact bound ha sp
    (lowest_le (da c x y) (labelsABC_mem (labs e (by simp))))
    (lowest_le (da c x y) (labelsABC_mem (labs f (by simp))))
    (lowest_le (sa c x y) (labelsABC_mem (labs g (by simp))))
    (lowest_le (sa c x y) (labelsABC_mem (labs h (by simp)))) ck

/-- The default pair ±2 is already in the candidate range for every
admissible endpoint. Keeping both signs also handles an empty range. -/
def floorABC (A : Nat) (f : Int → Int) := lowest f (labelsABC A)

private theorem floor_criterion (f : Int → Int) (zs : List Int) (k : Int) :
    k ≤ lowest f zs ↔ (k ≤ f 2 ∧ k ≤ f (-2)) ∧ ∀ z ∈ zs, k ≤ f z := by
  induction zs with
  | nil => simp [lowest]; omega
  | cons z zs ih =>
    rw [lowest,show (k ≤ min (f z) (lowest f zs)) ↔ k ≤ f z ∧ k ≤ lowest f zs by omega,ih]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨b,a,c⟩
    · rintro ⟨a,b,c⟩; exact ⟨b,a,c⟩

def negArg (f : Int → Int) (z : Int) := f (-z)

theorem floorABC_neg (A : Nat) (f : Int → Int) : floorABC A (negArg f) = floorABC A f := by
  have symm (z : Int) (hz : z ∈ labelsABC A) : -z ∈ labelsABC A := by
    apply Nineteen.signs_abs.mpr
    rw [Int.natAbs_neg]
    exact Nineteen.signs_abs.mp hz
  have h (k : Int) : k ≤ floorABC A (negArg f) ↔ k ≤ floorABC A f := by
    rw [floorABC,floorABC,floor_criterion,floor_criterion]
    simp only [negArg,Int.neg_neg]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨b,a⟩,fun z hz => by simpa using c _ (symm z hz)⟩,
      fun ⟨⟨a,b⟩,c⟩ => ⟨⟨b,a⟩,fun z hz => c _ (symm z hz)⟩⟩
  exact Int.le_antisymm ((h _).mp (Int.le_refl _)) ((h _).mpr (Int.le_refl _))

def shortABC (A : Nat) (n : Int) : Int :=
  if n=(A:Int) ∨ n= -((A:Int)-18) then -18 else 18

def longABC (A : Nat) (n : Int) : Int :=
  if n>0 then -(2*(A:Int)-18) else 2*(A:Int)-18

def viewABC (A : Nat) (n : Int) (d s : Int → Int) (K : Int) : Bool :=
  let L := 2*(A:Int)-18
  let u := shortABC A n
  let v := longABC A n
  decide (K ≤ 2*floorABC A d + s u + s v) &&
  decide (K ≤ d 18 + d (-18) + s u + floorABC A s) &&
  decide (K ≤ d L + d (-L) + s v + floorABC A s)

theorem gain_view (c : Trial) (A : Nat) (m n x y : Int) :
    gain c A m n x y =
      if m=n then viewABC A n (da c x y) (sa c x y) (Kcost c A m x y)
      else viewABC A n (sa c x y) (da c x y) (Kcost c A m x y) := by
  by_cases t : m=n
  · simp only [gain,good,if_pos t]; rfl
  · simp only [gain,good,if_neg t]; rfl

end Queen75.FourthLP
