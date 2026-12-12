import Queen75.GapRestriction
import Queen75.GapEnd

/-!
# Excluding the two gaps after adjoining reflected rows

Only the real columns, queens and diagonal labels enter the gap
restriction. The row list can be enlarged because every vacant row
of the original board still has to respect its radius bound.
-/
namespace Queen75.Full

theorem virtual_gap {qs : List Cell} {ys : List Int} {h A B : Int}
    (hb : Legal 75 qs) (hl : qs.length=38) (nx : (cols qs).length=40)
    (sub : rows qs ⊆ ys)
    (w : ZI.WideSymm (centred (cols qs) (19*h)) (centred ys 0)
      (centred (diff qs) (0-19*h)) A B)
    (perm : (centred (diff qs) (0-19*h)).Perm (centred (plus qs) (0+19*h))) : False :=
  gap_end_general hb hl sub w perm (gap_restriction_general hb hl nx w)

end Queen75.Full
