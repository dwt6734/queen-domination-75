import Queen75.FullMoments
import Queen75.WideSymm

/-!
# The possible gaps on the full grid

With the mean of the vacant rows equal to zero, the two maxima in
the scaled coordinates are multiples of 19. The last two opposite
labels bound the gap. A multiple of 38 would put all forty vacant
columns in one parity class of the original board.
-/
namespace Queen75.Full

private theorem column_bound {qs : List Cell} {x : Int} (hx : x ∈ cols qs) :
    -37 ≤ x ∧ x ≤ 37 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := (vacant_mem.mp hi).1
  omega

/-- A parity class of 75 consecutive integers has at most 38 members. -/
private theorem parity_limit {qs : List Cell} {p : Int}
    (par : ∀ y ∈ cols qs, y%2 = p%2) : (cols qs).length ≤ 38 := by
  let ps := (List.range 38).map fun (i : Nat) => 2*(i:Int)-37+(p+37)%2
  have sub : cols qs ⊆ ps := by
    intro y hy
    have := column_bound hy
    have := par y hy
    exact List.mem_map.mpr ⟨((y+37)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  have le := size_subset (cols_nd qs) sub
  simpa only [ps,List.length_map,List.length_range] using le

private theorem uniform_columns {xs ys ls : List Int} {A B : Int}
    (s : ZI.WideSymm xs ys ls A B) (b : B%38 = 0) (e : (A-B)%38 = 0)
    {x : Int} (hx : x ∈ xs) : x%76 = A%76 := by
  rcases (s.column_iff x).mp hx with h|h|⟨j,_,h⟩
  · rw [h]
  · omega
  · have h0 : ((j:Int)*(A-B))%38 = 0 := by
      rw [Int.mul_emod,e,Int.mul_zero,Int.zero_emod]
    rw [Int.add_mul,Int.mul_assoc,Int.one_mul] at h
    omega

private theorem spread {qs : List Cell} {x y a : Int} (hb : Legal 75 qs)
    (hx : x ∈ centred (diff qs) a) (hy : y ∈ centred (diff qs) a) :
    x-y ≤ 38*148 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,_⟩ := hb.2 p hp
  obtain ⟨_,_⟩ := hb.2 q hq
  omega

/-- The row list may include extra rows. Its maximum is still a
    multiple of 38 in the scaled coordinates. -/
theorem gap_restriction_general {qs : List Cell} {ys : List Int} {h A B : Int}
    (hb : Legal 75 qs) (hl : qs.length=38) (nx : (cols qs).length=40)
    (s : ZI.WideSymm (centred (cols qs) (19*h)) (centred ys 0)
      (centred (diff qs) (0-19*h)) A B) :
    A-B = 19 ∨ A-B = 57 := by
  have hi : A-B ≤ 76 := by
    obtain ⟨hp,hn⟩ := s.last_label
    have hs := spread hb hp hn
    rw [show (centred (diff qs) (0-19*h)).length = 38 by
      simp only [centred,diff,List.length_map,hl]] at hs
    change 37*(A-B) - -(37*(A-B)) ≤ 38*148 at hs
    omega
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp s.maxX
  obtain ⟨y,_,ey⟩ := List.mem_map.mp s.maxY
  have lo := s.gap
  by_cases even : (A-B)%38 = 0
  · have b : B%38 = 0 := by omega
    have limit := parity_limit (qs:=qs) (p:=x) (by
      intro z hz
      have hz' : 38*z-19*h ∈ centred (cols qs) (19*h) :=
        List.mem_map.mpr ⟨z,hz,rfl⟩
      have := uniform_columns s b even hz'
      omega)
    omega
  · omega

/-- Only the scaled gaps 19 and 57 are possible at zero row mean. -/
theorem gap_restriction {qs : List Cell} {r : List Int} {h A B : Int}
    (d : Data qs r h 0) (hb : Legal 75 qs)
    (s : ZI.WideSymm (centred (cols qs) (19*h)) (centred (rows qs) 0)
      (centred (diff qs) (0-19*h)) A B) :
    A-B = 19 ∨ A-B = 57 :=
  gap_restriction_general hb d.length d.nx s

end Queen75.Full
