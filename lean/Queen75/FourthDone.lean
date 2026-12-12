import Queen75.FourthConclusion
import Queen75.FourthABCComplete

/-! # Unconditional exclusion of both large central vacancy cases -/
namespace Queen75.Large
open Queen75.Four

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.impossible (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : False :=
  h.of_complete sel sp cap ok len FourthLP.complete

theorem Ten.impossible (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33)
    (ok : Legal 75 qs) (len : qs.length=38) : False :=
  h.of_complete sel sp cap ok len FourthLP.complete

end Queen75.Large
