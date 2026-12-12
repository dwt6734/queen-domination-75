import Queen75.EvenBoard
import Queen75.CrossArithmetic

/-!
Mixed orthodox lines (I.4), from ordinary board domination. Coordinates
are centred at (37,37). The two hypotheses on occupied lines require
each of the 37 even columns and each of the 38 odd rows to be occupied.
The proof keeps diagonal labels with their multiplicities throughout.
-/

namespace Queen75
namespace Cross

open Even

private def rows := (List.range 38).map fun (i : Nat) => 2*(i : Int)-37

private theorem rows_nodup : rows.Nodup := by
  unfold rows List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range

private theorem rows_permutation {l : List Int} (h : l.length = 38)
    (hs : rows ⊆ l) : l.Perm rows := by
  obtain ⟨r,hr⟩ := extraction _ _ rows_nodup hs
  have hl := hr.length_eq
  rw [List.length_append,show rows.length = 38 by decide] at hl
  have h0 : r.length = 0 := by omega
  rw [List.eq_nil_of_length_eq_zero h0,List.append_nil] at hr
  exact hr

private theorem even_col {qs : List Point} (h : (X qs).Perm axes)
    (p : Point) (hp : p ∈ qs) : p.1 % 2 = 0 := by
  have hx : p.1 ∈ axes := h.subset (List.mem_map_of_mem hp)
  obtain ⟨i,_,he⟩ := List.mem_map.mp hx
  omega

private theorem odd_row {qs : List Point} (h : (Y qs).Perm rows)
    (p : Point) (hp : p ∈ qs) : p.2 % 2 = 1 := by
  have hy : p.2 ∈ rows := h.subset (List.mem_map_of_mem hp)
  obtain ⟨i,_,he⟩ := List.mem_map.mp hy
  omega

/-- Choose one queen whose removal leaves a permutation of the even columns.
This works equally for a repeated even column and for a new odd column. -/
private theorem separate {l : List Point} (hx : axes ⊆ X l) (hy : rows ⊆ Y l)
    (hl : l.length = 38) (hb : InBoard l) (hf : Full l) :
    ∃ q qs, qs.length = 37 ∧ (X qs).Perm axes ∧ (Y (q :: qs)).Perm rows ∧
      InBoard (q :: qs) ∧ Full (q :: qs) := by
  obtain ⟨hx',_⟩ := one_extra axes_nodup hx (by decide)
    (by simp [X,hl]) (by decide)
  obtain ⟨q,hq,hq'⟩ := List.mem_map.mp
    (hx'.symm.subset List.mem_cons_self : (X l).sum ∈ X l)
  obtain ⟨w,hp⟩ : ∃ w, l.Perm (q :: w) := ⟨_,List.perm_cons_erase hq⟩
  have hn := hp.length_eq
  rw [List.length_cons] at hn
  have hxp : (X l).Perm (q.1 :: X w) := hp.map Prod.fst
  have hyp : (Y l).Perm (Y (q :: w)) := hp.map Prod.snd
  rw [← hq'] at hx'
  refine ⟨q,w,by omega,(hxp.symm.trans hx').cons_inv,
    hyp.symm.trans (rows_permutation (by simp [Y,hl]) hy),
    fun p h => hb p (hp.symm.subset h),?_⟩
  intro x y hx1 hx2 hy1 hy2
  obtain ⟨p,hp',h⟩ := hf x y hx1 hx2 hy1 hy2
  exact ⟨p,hp.subset hp',h⟩

private def Parities (qs : List Point) : Prop :=
  ∀ p ∈ qs, p.1%2 = 0 ∧ p.2%2 = 1

private def res (l : List Int) (e : Int) :=
  l.filter (fun z => decide (z%4 = e))

/-- At each core queen D and S give opposite odd residues. -/
private theorem split_counts {qs : List Point} (hp : Parities qs) :
    (res (D qs) 1).length + (res (D qs) 3).length = qs.length ∧
    (res (D qs) 1).length = (res (S qs) 3).length ∧
    (res (D qs) 3).length = (res (S qs) 1).length ∧
    (res (D qs) 1).sum + (res (D qs) 3).sum = (D qs).sum ∧
    (res (S qs) 1).sum + (res (S qs) 3).sum = (S qs).sum ∧
    sq (res (D qs) 1) + sq (res (D qs) 3) + (sq (res (S qs) 1) +
      sq (res (S qs) 3)) = sq (D qs) + sq (S qs) := by
  induction qs with
  | nil => decide
  | cons p l ih =>
    have ht := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hv := hp p List.mem_cons_self
    have hc : (p.1-p.2)%4 = 1 ∧ (p.1+p.2)%4 = 3 ∨
        (p.1-p.2)%4 = 3 ∧ (p.1+p.2)%4 = 1 := by omega
    rcases hc with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [res,D,S,sq,List.map_cons,List.filter_cons,List.sum_cons,
        a,b,decide_eq_true_eq,if_true,show ((1:Int)=3) = False by decide,
        show ((3:Int)=1) = False by decide,if_false,List.length_cons] at ht ⊢ <;> omega

private theorem bounded {qs : List Point} (hb : InBoard qs) (hp : Parities qs)
    (e : Int) : Bounded (res (D qs) e) ∧ Bounded (res (S qs) e) := by
  constructor
  · intro u hu
    obtain ⟨p,h,h'⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    have := hb p h
    have := hp p h
    omega
  · intro u hu
    obtain ⟨p,h,h'⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
    have := hb p h
    have := hp p h
    omega

private theorem z_facts (i : Nat) :
    (z i)%4 = 1 ∧ (z i).natAbs = 2*i+1 := by
  unfold z
  split <;> omega

/-- An odd-column even-row target must be covered diagonally, except
possibly if it lies in the one exceptional column. The predicate E
records the sum of the two labels in that exceptional column. -/
private def Hits (qs : List Point) (E : Int → Prop) : Prop :=
  ∀ x y : Int, -37 ≤ x → x ≤ 37 → -37 ≤ y → y ≤ 37 →
    x%2 = 1 → y%2 = 0 → x-y ∈ D qs ∨ x+y ∈ S qs ∨ E (2*x)

private theorem hits_core {qs : List Point} (hp : Parities qs) (hf : Full qs) :
    Hits qs (fun _ => False) := by
  intro x y hx hX hy hY hx' hy'
  obtain ⟨p,h,pv⟩ := hf x y hx hX hy hY
  have := hp p h
  rcases pv with he|he|he|he
  · omega
  · omega
  · exact Or.inl (List.mem_map.mpr ⟨p,h,he⟩)
  · exact Or.inr (Or.inl (List.mem_map.mpr ⟨p,h,he⟩))

private theorem hits_exceptional {qs : List Point} {q : Point} (hp : Parities qs)
    (hf : Full (q :: qs)) (hq : q.1%2 = 1 ∧ q.2%2 = 1) :
    Hits qs (fun s => s = 2*q.1) := by
  intro x y hx hX hy hY hx' hy'
  obtain ⟨p,h,pv⟩ := hf x y hx hX hy hY
  rcases List.mem_cons.mp h with rfl|hw
  · right; right; omega
  have := hp p hw
  rcases pv with he|he|he|he
  · omega
  · omega
  · exact Or.inl (List.mem_map.mpr ⟨p,hw,he⟩)
  · exact Or.inr (Or.inl (List.mem_map.mpr ⟨p,hw,he⟩))

private theorem label_pair {qs : List Point} {E : Int → Prop} (hh : Hits qs E)
    (d s e : Int) (he : e = 1 ∨ e = 3) (hd : d%4 = e) (hs : s%4 = e)
    (bound : d.natAbs + s.natAbs ≤ 74) :
    d ∈ res (D qs) e ∨ s ∈ res (S qs) e ∨ E (d+s) := by
  let x := (d+s)/2
  let y := (s-d)/2
  have h : -37 ≤ x ∧ x ≤ 37 ∧ -37 ≤ y ∧ y ≤ 37 ∧ x%2 = 1 ∧ y%2 = 0 ∧
      x-y = d ∧ x+y = s ∧ 2*x = d+s := by
    dsimp [x,y]; omega
  obtain ⟨hx,hX,hy,hY,hx',hy',hd',hs',h2⟩ := h
  have hv := hh x y hx hX hy hY hx' hy'
  rw [hd',hs',h2] at hv
  rcases hv with hm|hm|hm
  · exact Or.inl (List.mem_filter.mpr ⟨hm,decide_eq_true hd⟩)
  · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩))
  · exact Or.inr (Or.inr hm)

private theorem plus_grid {qs : List Point} {E : Int → Prop} (hh : Hits qs E)
    (i j : Nat) (h : i+j ≤ 36) :
    z i ∈ res (D qs) 1 ∨ z j ∈ res (S qs) 1 ∨ E (z i + z j) := by
  obtain ⟨hi,hi'⟩ := z_facts i
  obtain ⟨hj,hj'⟩ := z_facts j
  exact label_pair hh _ _ _ (.inl rfl) hi hj (by omega)

private theorem minus_grid {qs : List Point} {E : Int → Prop} (hh : Hits qs E)
    (i j : Nat) (h : i+j ≤ 36) :
    -z i ∈ res (D qs) 3 ∨ -z j ∈ res (S qs) 3 ∨ E (-z i + -z j) := by
  obtain ⟨hi,hi'⟩ := z_facts i
  obtain ⟨hj,hj'⟩ := z_facts j
  exact label_pair hh _ _ _ (.inr rfl) (by omega) (by omega) (by omega)

/-- The column permutation after removing q and row permutation before
removing q give all four axis moments needed in the two cases. -/
private theorem axis_moments {qs : List Point} {q : Point}
    (hx : (X qs).Perm axes) (hy : (Y (q :: qs)).Perm rows) :
    (X qs).sum = 0 ∧ (Y (q :: qs)).sum = 0 ∧
    sq (X qs) = 16872 ∧ sq (Y (q :: qs)) = 18278 := by
  refine ⟨(perm_sum hx).trans (by decide),(perm_sum hy).trans (by decide),?_,?_⟩
  · have hs : sq (X qs) = sq axes := perm_sum (hx.map (fun x => x*x))
    exact hs.trans (by decide)
  · have hs : sq (Y (q :: qs)) = sq rows := perm_sum (hy.map (fun x => x*x))
    exact hs.trans (by decide)

private theorem repeated_case (arith : repeatedImpossible)
    {qs : List Point} {q : Point} (hlen : qs.length = 37)
    (hx : (X qs).Perm axes) (hy : (Y (q :: qs)).Perm rows)
    (hb : InBoard (q :: qs)) (hf : Full (q :: qs)) (hq : q.1%2 = 0) : False := by
  have hp : Parities (q :: qs) := by
    intro p h
    refine ⟨?_,odd_row hy p h⟩
    rcases List.mem_cons.mp h with rfl|ht
    · exact hq
    · exact even_col hx p ht
  have hh := hits_core hp hf
  obtain ⟨n,a,b,ds,ss,s2⟩ := split_counts hp
  obtain ⟨bp,cp⟩ := bounded hb hp 1
  obtain ⟨bm,cm⟩ := bounded hb hp 3
  have hbq := hb q List.mem_cons_self
  obtain ⟨x0,y0,x2,y2⟩ := axis_moments hx hy
  obtain ⟨d0,s0,e⟩ := energy (q :: qs)
  have xq : (X (q :: qs)).sum = q.1 + (X qs).sum := rfl
  have xq2 : sq (X (q :: qs)) = q.1*q.1 + sq (X qs) := rfl
  rw [List.length_cons,hlen] at n
  refine arith _ _ _ _ q.1 n a b bp cp bm cm (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_ ?_
  · intro i j ij
    simpa only [or_false] using plus_grid hh i j ij
  · intro i j ij
    simpa only [or_false] using minus_grid hh i j ij

private theorem exceptional_case (arith : exceptionalImpossible)
    {qs : List Point} {q : Point} (hlen : qs.length = 37)
    (hx : (X qs).Perm axes) (hy : (Y (q :: qs)).Perm rows)
    (hb : InBoard (q :: qs)) (hf : Full (q :: qs)) (hq : q.1%2 = 1) : False := by
  have hp : Parities qs := fun p h =>
    ⟨even_col hx p h,odd_row hy p (List.mem_cons_of_mem _ h)⟩
  have hh := hits_exceptional hp hf ⟨hq,odd_row hy q List.mem_cons_self⟩
  obtain ⟨n,a,b,ds,ss,s2⟩ := split_counts hp
  have hbt : InBoard qs := fun p h => hb p (List.mem_cons_of_mem _ h)
  obtain ⟨bp,cp⟩ := bounded hbt hp 1
  obtain ⟨bm,cm⟩ := bounded hbt hp 3
  obtain ⟨r1,r2,t1,t2⟩ := hb q List.mem_cons_self
  obtain ⟨x0,y0,x2,y2⟩ := axis_moments hx hy
  obtain ⟨d0,s0,e⟩ := energy qs
  have yq : (Y (q :: qs)).sum = q.2 + (Y qs).sum := rfl
  have yq2 : sq (Y (q :: qs)) = q.2*q.2 + sq (Y qs) := rfl
  exact arith _ _ _ _ q.1 q.2 (n.trans hlen) a b bp cp bm cm r1 r2 t1 t2
    (by omega) (by omega) (by omega) (plus_grid hh) (minus_grid hh)

end Cross

open Cross Even

/-- The zero-based odd columns and zero-based even rows cannot all be
occupied. In centred coordinates these are the even columns and odd rows. -/
theorem no_mixed_lines {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (len : qs.length = 38)
    (hx : ∀ x : Nat, x < 75 → x%2 = 1 → x ∈ qs.map Prod.fst)
    (hy : ∀ y : Nat, y < 75 → y%2 = 0 → y ∈ qs.map Prod.snd) : False := by
  have hx' : axes ⊆ X (qs.map centre) := by
    intro x h
    obtain ⟨i,hi,hx'⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    obtain ⟨p,hp,hp'⟩ := List.mem_map.mp (hx (2*i+1) (by omega) (by omega))
    exact List.mem_map.mpr ⟨centre p,List.mem_map_of_mem hp,by dsimp [centre]; omega⟩
  have hy' : rows ⊆ Y (qs.map centre) := by
    intro y h
    obtain ⟨i,hi,hy'⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    obtain ⟨p,hp,hp'⟩ := List.mem_map.mp (hy (2*i) (by omega) (by omega))
    exact List.mem_map.mpr ⟨centre p,List.mem_map_of_mem hp,by dsimp [centre]; omega⟩
  obtain ⟨q,l,hl,hX,hY,hb,hf⟩ := separate hx' hy' (by simp [len])
    (centre_board ok) (centre_full dom)
  by_cases h : q.1%2 = 0
  · exact repeated_case no_repeated hl hX hY hb hf h
  · exact exceptional_case no_exceptional hl hX hY hb hf (by omega)

end Queen75
