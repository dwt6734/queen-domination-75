import Queen75.Frontier

/-! Explicit counting in the two coordinate lists. A line used by
three queens contributes two to the number of repeated occurrences. -/
namespace Queen75

def usedCount (xs : List Nat) := ((List.range 75).filter xs.contains).length

def repeats (qs : List Cell) :=
  (qs.length - usedCount (qs.map Prod.fst)) +
  (qs.length - usedCount (qs.map Prod.snd))

theorem repeat_formula {qs : List Cell} (hk : qs.length = 38) :
    nCols qs + nRows qs = 74 + repeats qs := by
  have lp (xs : List Nat) : usedCount xs + (vacant 75 xs).length = 75 := by
    have := length_partition (List.range 75) xs.contains
    simpa only [usedCount,vacant,List.length_range] using this
  have x := lp (qs.map Prod.fst)
  have y := lp (qs.map Prod.snd)
  have a := vacant_size 75 (qs.map Prod.fst)
  have b := vacant_size 75 (qs.map Prod.snd)
  rw [List.length_map,hk] at a b
  rw [total_cols,total_rows,repeats,hk]
  omega

theorem repeats_le_three {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) : repeats qs ≤ 3 := by
  have le := at_most_three_repeats ok dom hk
  rw [← total_cols,← total_rows,repeat_formula hk] at le
  omega

theorem three_profile {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (h : repeats qs = 3) : Balanced19 qs ∧ Three qs :=
  at_three ok dom hk (by rw [repeat_formula hk,h])

def zeroPairs (a b : Nat) : Prop :=
  (a = 18 ∧ b = 17) ∨ (a = 19 ∧ b = 18) ∨
  (a = 20 ∧ b = 19) ∨ (a = 20 ∧ b = 17)

/-- In the zero-repeat balanced case, these are the four possibilities
for the numbers of vacant even centred lines, larger count first. -/
theorem zero_profile {qs : List Cell} (hk : qs.length = 38) (h : repeats qs = 0)
    (bal : Balanced19 qs) :
    zeroPairs (vc qs 1) (vr qs 1) ∨ zeroPairs (vr qs 1) (vc qs 1) := by
  have eq := repeat_formula hk
  obtain ⟨p,q⟩ := group_lengths qs
  obtain ⟨u,v,w,y⟩ := occupancy_bounds qs
  obtain ⟨a,b,_,_,c,d,_,_,e,f,_⟩ := bal
  unfold nCols nRows at eq
  have parity : (vc qs 1 + vr qs 1)%2 = 1 := by omega
  clear eq p q u v w y a b
  unfold zeroPairs
  omega

end Queen75
