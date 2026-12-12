import Queen75.ABase
import Queen75.Odd

/-!
# Appendix A.3. From a board to four lists of half-labels

We first normalize the last queen by symmetries of the entire placement.
The zero sums, total energy and the condition on pairs of omitted labels
then follow from the doubled-coordinate statements in Queen75.Odd.
-/
namespace Queen75.Even

private structure AxisBoard (qs : List Point) (q : Point) : Prop where
  board : InBoard (q :: qs)
  full : Full (q :: qs)
  core : Core qs
  len : qs.length = 37

private def inside (p : Point) : Prop :=
  -37 ≤ p.1 ∧ p.1 ≤ 37 ∧ -37 ≤ p.2 ∧ p.2 ≤ 37

private def hitsAxis (p z : Point) : Prop :=
  p.1 = z.1 ∨ p.2 = z.2 ∨ p.1-p.2 = z.1-z.2 ∨ p.1+p.2 = z.1+z.2

/-- All three symmetries used below are involutions. -/
private theorem motion {qs : List Point} {q : Point} (b : AxisBoard qs q)
    (g : Point → Point)
    (hb : ∀ p, inside p → inside (g p))
    (hc : ∀ p, p.1%2 = 0 ∧ p.2%2 = 0 → (g p).1%2 = 0 ∧ (g p).2%2 = 0)
    (hf : ∀ p z, hitsAxis p (g z) → hitsAxis (g p) z) :
    AxisBoard (qs.map g) (g q) := by
  refine ⟨?_,?_,?_,by simp [b.len]⟩
  · intro p hp
    change p ∈ (q :: qs).map g at hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact hb r (b.board r hr)
  · intro x y hx hX hy hY
    obtain ⟨a,c,d,e⟩ := hb (x,y) ⟨hx,hX,hy,hY⟩
    obtain ⟨p,hp,h⟩ := b.full _ _ a c d e
    exact ⟨g p,List.mem_map.mpr ⟨p,hp,rfl⟩,hf p (x,y) h⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact hc r (b.core r hr)

private theorem normalize {qs : List Point} {q : Point} (b : AxisBoard qs q) :
    ∃ rs r, AxisBoard rs r ∧ 0 < (r.1-r.2)/2 ∧ ((r.1-r.2)/2)%2 = 1 ∧
      0 ≤ (r.1+r.2)/2 ∧ ((r.1+r.2)/2)%2 = 0 ∧
      (r.1-r.2)/2 + (r.1+r.2)/2 ≤ 37 := by
  -- Reflect the second coordinate to interchange the half-labels.
  have h₁ : ∃ ts t, AxisBoard ts t ∧ ((t.1-t.2)/2)%2 = 1 := by
    by_cases h : ((q.1-q.2)/2)%2 = 1
    · exact ⟨qs,q,b,h⟩
    have ho := last_odd b.core b.full b.board b.len
    have m := motion b (fun p => (p.1,-p.2))
      (by intro p hp; simp only [inside] at hp ⊢; omega)
      (by intro p hp; dsimp; omega)
      (by intro p z hh; simp only [hitsAxis] at hh ⊢; omega)
    exact ⟨_,_,m,by dsimp; omega⟩
  obtain ⟨ts,t,bt,ot⟩ := h₁
  -- Transposition negates only the difference.
  have h₂ : ∃ us u, AxisBoard us u ∧ ((u.1-u.2)/2)%2 = 1 ∧ 0 < (u.1-u.2)/2 := by
    by_cases h : 0 < (t.1-t.2)/2
    · exact ⟨ts,t,bt,ot,h⟩
    have ho := last_odd bt.core bt.full bt.board bt.len
    have m := motion bt (fun p => (p.2,p.1))
      (by intro p hp; simp only [inside] at hp ⊢; omega)
      (by intro p hp; exact hp.symm)
      (by intro p z hh; simp only [hitsAxis] at hh ⊢; omega)
    exact ⟨_,_,m,by dsimp; omega,by dsimp; omega⟩
  obtain ⟨us,u,bu,ou,pu⟩ := h₂
  -- Reflection across the other diagonal negates only the sum.
  have ho := last_odd bu.core bu.full bu.board bu.len
  have hb := bu.board u List.mem_cons_self
  by_cases h : 0 ≤ (u.1+u.2)/2
  · exact ⟨us,u,bu,pu,ou,h,by omega,by omega⟩
  have m := motion bu (fun p => (-p.2,-p.1))
    (by intro p hp; simp only [inside] at hp ⊢; omega)
    (by intro p hp; dsimp; omega)
    (by intro p z hh; simp only [hitsAxis] at hh ⊢; omega)
  exact ⟨_,_,m,by dsimp; omega,by dsimp; omega,by dsimp; omega,
    by dsimp; omega,by dsimp; omega⟩

/-- Select one parity after division by two. -/
private def halfPart (zs : List Int) (p : Int) := (part zs p).map fun z => z / 2

private theorem half_member {zs : List Int} {p z : Int} (h : 2*z ∈ zs) (hp : z%2 = p) :
    z ∈ halfPart zs p := by
  apply List.mem_map.mpr
  exact ⟨2*z,List.mem_filter.mpr ⟨h,decide_eq_true (by omega)⟩,by omega⟩

private theorem half_side {zs : List Int} {p J : Int}
    (hz : ∀ z ∈ zs, -72 ≤ z ∧ z ≤ 72 ∧ z%2 = 0)
    (hl : ((part zs p).length:Int) = J+1) (hj : J%2 = p) :
    Side J (halfPart zs p) := by
  constructor
  · simpa only [halfPart,List.length_map] using hl
  · intro z hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hw',hp⟩ := List.mem_filter.mp hw
    have hw0 := hz w hw'
    have hw4 := of_decide_eq_true hp
    omega

private theorem half_square (a : Int) (ha : a%2 = 0) :
    a*a = 4*((a/2)*(a/2)) := by
  have he : 2*(a/2) = a := by omega
  calc
    a*a = (2*(a/2))*(2*(a/2)) := by rw [he]
    _ = 4*((a/2)*(a/2)) := by
      rw [Int.mul_assoc,Int.mul_left_comm (a/2) 2,← Int.mul_assoc]
      rfl

private theorem half_moments {zs : List Int}
    (hz : ∀ z ∈ zs, -72 ≤ z ∧ z ≤ 72 ∧ z%2 = 0) :
    zs.sum = 2*((halfPart zs 0).sum + (halfPart zs 1).sum) ∧
    sq zs = 4*(sq (halfPart zs 0) + sq (halfPart zs 1)) := by
  induction zs with
  | nil => decide
  | cons a zs ih =>
    have ha := (hz a List.mem_cons_self).2.2
    have ih' := ih (fun z h => hz z (List.mem_cons_of_mem _ h))
    have hs := half_square a ha
    have h : a%4 = 0 ∨ a%4 = 2 := by omega
    rcases h with h|h <;>
      simp only [halfPart,part,List.filter_cons,h,decide_eq_true_eq,Int.mul_zero,
        Int.mul_one,if_true,show ((0:Int)=2) = False by decide,
        show ((2:Int)=0) = False by decide,if_false,sq,List.map_cons,List.sum_cons]
        at ih' ⊢ <;> omega

private theorem half_bounds {qs : List Point} {q : Point} (b : AxisBoard qs q) :
    (∀ z ∈ D qs, -72 ≤ z ∧ z ≤ 72 ∧ z%2 = 0) ∧
    (∀ z ∈ S qs, -72 ≤ z ∧ z ≤ 72 ∧ z%2 = 0) := by
  constructor <;> intro z hz <;>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz <;>
    have hc := b.core p hp <;>
    have hb := b.board p (List.mem_cons_of_mem _ hp) <;>
    omega

/-- Opposite parities place both extra labels in the second pair. -/
private theorem half_meet {L e f : Int} {d s : List Int}
    (hn : Near d s e f) (hl : L%2 = 0) (he : e%2 = 1) (hf : f%2 = 0) :
    Meet L e f (halfPart d 0) (halfPart s 1) ∧
    Meet (35-L) e f (e :: halfPart d 1) (f :: halfPart s 0) := by
  constructor
  · intro z w hz hw hb hd hs
    rcases hn z w (by omega) hb with h|h|h|h|h
    · exact False.elim (hd (half_member h (by omega)))
    · omega
    · exact False.elim (hs (half_member h (by omega)))
    · omega
    · exact h
  · intro z w hz hw hb hd hs
    rcases hn z w (by omega) hb with h|h|h|h|h
    · exact False.elim (hd (List.mem_cons.mpr (.inr (half_member h (by omega)))))
    · exact False.elim (hd (List.mem_cons.mpr (.inl h)))
    · exact False.elim (hs (List.mem_cons.mpr (.inr (half_member h (by omega)))))
    · exact False.elim (hs (List.mem_cons.mpr (.inl h)))
    · exact h

/-- Any dominating board with a core of 37 even--even queens gives a
normalized instance of the four-list problem. No distinctness of
diagonal labels is assumed. -/
theorem core_reduction {qs : List Point} {q : Point}
    (hb : InBoard (q :: qs)) (hf : Full (q :: qs)) (hc : Core qs)
    (hlen : qs.length = 37) :
    ∃ (L e f : Int) (x y t v : List Int), Reduced L e f x y t v := by
  obtain ⟨rs,r,b,ep,eo,fp,fe,bd⟩ := normalize (AxisBoard.mk hb hf hc hlen)
  obtain ⟨_,_,hd,hs,hen,hn⟩ := core_moments b.core b.full b.board b.len
  obtain ⟨odd,equal₀,equal₁,totals⟩ := odd_count b.core b.len hd
  have total : (part (D rs) 0).length + (part (S rs) 1).length = 37 :=
    totals 0 (.inl rfl)
  let L := ((part (D rs) 0).length:Int) - 1
  have lo : 0 ≤ L := by unfold L; omega
  have hi : L ≤ 36 := by unfold L; omega
  have even : L%2 = 0 := by unfold L; omega
  have odd' : (35-L)%2 = 1 := by omega
  obtain ⟨xd,ys⟩ := half_bounds b
  obtain ⟨sumd,end'⟩ := half_moments xd
  obtain ⟨sums,ens⟩ := half_moments ys
  obtain ⟨xy,tv⟩ := half_meet hn even eo fe
  exact ⟨L,_,_,halfPart (D rs) 0,halfPart (S rs) 1,halfPart (D rs) 1,halfPart (S rs) 0,
    lo,hi,even,ep,eo,fp,fe,bd,
    half_side xd (by unfold L; omega) even,
    half_side ys (by unfold L; omega) odd',
    half_side xd (by unfold L; omega) odd',
    half_side ys (by unfold L; omega) even,
    by omega,by omega,by omega,xy,tv⟩

end Queen75.Even
