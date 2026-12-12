import Queen75.FullMoments
import Queen75.WideSymm

/-!
# The two half-integral gaps in I.9

The coordinates have been scaled by 38. For a gap of 19 the two labels
of any queen bound its row by 18 in the original centred coordinates.
For a gap of 57 the sum of the two labels forces that row to be divisible
by three. Either restriction leaves the top row vacant. Its distance
from the origin is then already the largest possible column radius.
-/
namespace Queen75.Full

private theorem col_bound {qs : List Cell} {h x : Int}
    (hx : x ∈ centred (cols qs) (19*h)) :
    -1406 - 19*h ≤ x ∧ x ≤ 1406 - 19*h := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  have hk' := (vacant_mem.mp hk).1
  omega

private theorem inner_rows {qs : List Cell} {ys : List Int} {h A B : Int}
    (hl : qs.length = 38) (ok : Legal 75 qs)
    (w : ZI.WideSymm (centred (cols qs) (19*h)) (centred ys 0)
      (centred (diff qs) (0-19*h)) A B)
    (perm : (centred (diff qs) (0-19*h)).Perm (centred (plus qs) (0+19*h)))
    (gap : A-B=19 ∨ A-B=57) (q : Cell) (hq : q ∈ qs) :
    0 < q.2 ∧ q.2 < 74 := by
  have len : (centred (diff qs) (0-19*h)).length = 38 := by
    simp [centred, diff, hl]
  have hd : 38*((q.2:Int)-q.1)-(0-19*h) ∈ centred (diff qs) (0-19*h) :=
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q,hq,rfl⟩, rfl⟩
  have hs : 38*((q.2:Int)+q.1-74)-(0+19*h) ∈ centred (plus qs) (0+19*h) :=
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q,hq,rfl⟩, rfl⟩
  have legal := (ok.2 q hq).2
  rcases gap with small|large
  · obtain ⟨i,hi,di⟩ := (w.label_iff _).mp hd
    obtain ⟨j,hj,sj⟩ := (w.label_iff _).mp (perm.symm.subset hs)
    rw [len] at hi hj
    rw [small] at di sj
    have b : -18 ≤ (q.2:Int)-37 ∧ (q.2:Int)-37 ≤ 18 := by omega
    omega
  · have dv := w.label_dvd hd
    have sv := w.label_dvd (perm.symm.subset hs)
    rw [large] at dv sv
    obtain ⟨i,hi⟩ := dv
    obtain ⟨j,hj⟩ := sv
    have m : ((q.2:Int)-37)%3 = 0 := by omega
    omega

/-- The extremal occupied-row restriction gives a contradiction
    for any integer row list containing every original vacancy. -/
theorem gap_end_general {qs : List Cell} {ys : List Int} {h A B : Int}
    (ok : Legal 75 qs) (hl : qs.length=38) (sub : rows qs ⊆ ys)
    (w : ZI.WideSymm (centred (cols qs) (19*h)) (centred ys 0)
      (centred (diff qs) (0-19*h)) A B)
    (perm : (centred (diff qs) (0-19*h)).Perm (centred (plus qs) (0+19*h)))
    (gap : A-B=19 ∨ A-B=57) : False := by
  have top : 74 ∈ vacant 75 (qs.map Prod.snd) := by
    refine vacant_mem.mpr ⟨by decide, ?_⟩
    intro mem
    obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
    have := inner_rows hl ok w perm gap q hq
    omega
  have t : 1406 ∈ centred ys 0 :=
    List.mem_map.mpr ⟨37,sub (List.mem_map.mpr ⟨74,top,rfl⟩),rfl⟩
  have hb := (w.boundY _ t).2
  have hi := (col_bound w.maxX).2
  have lo := (col_bound ((w.column_iff (-A)).mpr (.inr (.inl rfl)))).1
  have lt := w.gap
  omega

/-- The top vacant row would force B to be at least 1406, whereas
the presence of both A and -A among the columns gives A at most 1406. -/
theorem gap_end {qs : List Cell} {r : List Int} {h A B : Int}
    (d : Data qs r h 0) (ok : Legal 75 qs)
    (w : ZI.WideSymm (centred (cols qs) (19*h)) (centred (rows qs) 0)
      (centred (diff qs) (0-19*h)) A B)
    (perm : (centred (diff qs) (0-19*h)).Perm (centred (plus qs) (0+19*h)))
    (gap : A-B=19 ∨ A-B=57) : False :=
  gap_end_general ok d.length (fun _ hz => hz) w perm gap

end Queen75.Full
