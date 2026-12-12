import Queen75.ExDefs
namespace Queen75.Imbalance
open Queen75.Spacing

def mag (z : Int) : Int := z.natAbs
def over (c l : Int) : Int := if c-18 ≤ l ∧ l ≤ c+18 then 1 else 0

def hits4 (A F l : Int) : Int :=
  over (A-F) l + over (F-A) l + over (A+F-18) l + over (18-A-F) l

def val (s : Int) : Int := min (s*s) 400

def band (A F s : Int) : Prop :=
  (s%2 = A%2 ∧ A-18 ≤ mag s ∧ mag s ≤ A) ∨
  (s%2 ≠ A%2 ∧ F-17 ≤ mag s ∧ mag s ≤ F-1)

instance (A F s : Int) : Decidable (band A F s) := by unfold band; infer_instance

def pay (A F s : Int) : Int := if band A F s then 0 else val s

def credit (A F l : Int) : Int :=
  (if mag l ≤ 18 then l*l else 0) +
  (if A=27 ∧ mag l = 18+mag (A-F) then 800 else 0)

def tot (f : Int → Int) (xs : List Int) : Int := (xs.map f).sum
def cap (A F : Int) (zs : List Int) :=
  tot (hits4 A F) (distinct zs)
def allowance (A F : Int) (zs : List Int) :=
  tot (credit A F) (distinct zs)
def charge (A F : Int) (ps : List Pt) :=
  tot (pay A F) (ps.map Prod.fst) + tot (pay F A) (ps.map Prod.snd)


def earned (A F l : Int) : Int := 800*hits4 A F l - credit A F l

def Pointwise (A F : Int) : Prop :=
  ∀ s t : Int, s%2=t%2 → ∀ d r : Int,
    (d=0 ∨ d=earned A F (t-s)) → (r=0 ∨ r=earned A F (t+s)) →
    2*(pay A F s + pay F A t)+d+r ≤ 3200

end Queen75.Imbalance
