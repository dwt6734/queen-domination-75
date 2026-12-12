import Queen75.Profile

/-!
# Orthodox placements on the 75 by 75 board

A placement is orthodox here if one parity class of lines on each
axis is fully occupied. The coordinates 0 through 74 have parity
opposite to the corresponding centred coordinates. In particular
the group indexed by (1,1) is the centred even--even group.
-/
namespace Queen75

/-- Zero vacancies in one class gives the corresponding pointwise
occupancy assertion. -/
private theorem occupied_class {ts : List Nat} {i : Nat}
    (h : (byParity id (vacant 75 ts) i).length = 0) :
    ∀ t : Nat, t < 75 → t % 2 = i → t ∈ ts := by
  intro t ht hp
  by_cases hh : t ∈ ts
  · exact hh
  · have hm : t ∈ byParity id (vacant 75 ts) i :=
      List.mem_filter.mpr ⟨vacant_mem.mpr ⟨ht,hh⟩, beq_iff_eq.mpr hp⟩
    have := List.length_pos_of_mem hm
    omega

/-- Transpose a mixed orthodox board to the orientation with all
centred even columns and all centred odd rows occupied. -/
theorem orthodox_swap {qs : List Cell} (hb : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (hx : ∀ x : Nat, x < 75 → x % 2 = 0 → x ∈ qs.map Prod.fst)
    (hy : ∀ y : Nat, y < 75 → y % 2 = 1 → y ∈ qs.map Prod.snd) :
    Legal 75 (qs.map Prod.swap) ∧ Dominates 75 (qs.map Prod.swap) ∧
    (qs.map Prod.swap).length = 38 ∧
    (∀ x : Nat, x < 75 → x % 2 = 1 → x ∈ (qs.map Prod.swap).map Prod.fst) ∧
    (∀ y : Nat, y < 75 → y % 2 = 0 → y ∈ (qs.map Prod.swap).map Prod.snd) := by
  refine ⟨⟨?_,?_⟩,?_,by simp [hk],?_,?_⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} h e => h (Prod.swap_inj.mp e)) hb.1)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (hb.2 q hq).symm
  · intro p hp
    obtain ⟨q,hq,ha⟩ := dom p.swap hp.symm
    refine ⟨q.swap,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    simp only [Attacks, Prod.fst_swap, Prod.snd_swap] at ha ⊢
    omega
  · simpa [List.map_map, Function.comp_def] using hy
  · simpa [List.map_map, Function.comp_def] using hx

/-- With both centred even classes occupied there are at least 36
even--even queens. At equality the other two queens have mixed
parity, so 36 diagonal pairs must cover a tight odd-sided grid. -/
theorem orthodox_core_bound (ev : EvenTight)
    {qs : List Cell} (dom : Dominates 75 qs) (hk : qs.length = 38)
    (xc : vc qs 1 = 0) (yr : vr qs 1 = 0) :
    37 ≤ (cellGroup qs 1 1).length := by
  obtain ⟨x₀,x₁,y₀,y₁⟩ := occupancy_bounds qs
  obtain ⟨g₀,g₁⟩ := group_lengths qs
  have gp := parity_lengths squareSum qs
  by_cases hc : 37 ≤ (cellGroup qs 1 1).length
  · exact hc
  exfalso
  have hx : 37 ≤ vc qs 0 := by omega
  have hy : 37 ≤ vr qs 0 := by omega
  have hg : (byParity squareSum qs 0).length = 36 := by omega
  let xs := byParity id (vacant 75 (qs.map Prod.fst)) 0
  let ys := byParity id (vacant 75 (qs.map Prod.snd)) 0
  change 37 ≤ xs.length at hx
  change 37 ≤ ys.length at hy
  have nx : xs.Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have ny : ys.Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have cov : GridCovered xs ys (byParity squareSum qs 0) :=
    subgrid_colour (vacancy_grid dom) 0 0
  have b := grid_bound nx ny (by omega) (by omega) cov
  have he := ev nx ny cov (by omega) (by omega) (by omega)
  omega

/-- A filter containing at least 37 of 38 entries leaves at most
one entry to place first. The remaining 37 may stay in list order. -/
private theorem split_filter {qs : List Cell} {p : Cell → Bool} (hk : qs.length = 38)
    (hn : 37 ≤ (qs.filter p).length) :
    ∃ q rs, qs.Perm (q :: rs) ∧ rs.length = 37 ∧ (∀ t ∈ rs, p t = true) := by
  have hperm := (List.filter_append_perm p qs).symm.trans List.perm_append_comm
  have hall : ∀ t ∈ qs.filter p, p t = true := fun _ h => (List.mem_filter.mp h).2
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  cases hother : qs.filter (fun x => !p x) with
  | nil =>
    rw [hother,List.nil_append] at hperm
    cases hyes : qs.filter p with
    | nil => rw [hyes] at hn; simp at hn
    | cons q rs =>
      rw [hyes] at hperm hall
      have h := hperm.length_eq
      rw [List.length_cons] at h
      exact ⟨q,rs,hperm,by omega,fun t ht => hall t (List.mem_cons_of_mem _ ht)⟩
  | cons q rest =>
    rw [hother,List.length_cons] at hlen
    have he : rest = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hother,he,List.cons_append,List.nil_append] at hperm
    exact ⟨q,qs.filter p,hperm,by omega,hall⟩

/-- Reorder the queens to display the even core, preserving the
placement, legality and domination. The exceptional queen is forced
to have odd centred coordinates by Appendix A. -/
theorem orthodox_core {qs : List Cell} (hb : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (hn : 37 ≤ (cellGroup qs 1 1).length) :
    ∃ q rs, qs.Perm (q :: rs) ∧ Legal 75 (q :: rs) ∧ Dominates 75 (q :: rs) ∧
      rs.length = 37 ∧ Even.Core (rs.map Even.centre) ∧
      (Even.centre q).1 % 2 = 1 ∧ (Even.centre q).2 % 2 = 1 := by
  unfold cellGroup at hn
  obtain ⟨q,rs,perm,hl,hr⟩ := split_filter hk hn
  have hb' : Legal 75 (q :: rs) :=
    ⟨perm.nodup hb.1,fun t ht => hb.2 t (perm.symm.subset ht)⟩
  have dom' : Dominates 75 (q :: rs) := by
    intro p hp
    obtain ⟨t,ht,ha⟩ := dom p hp
    exact ⟨t,perm.subset ht,ha⟩
  have core : Even.Core (rs.map Even.centre) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    have hh := hr t ht
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    simp only [Even.centre]
    omega
  exact ⟨q,rs,perm,hb',dom',hl,core,Even.exceptional_odd_odd hb' dom' hl core⟩

/-- The three orthodox alternatives in centred coordinates are all
odd lines occupied, mixed lines occupied up to transposition, and
an odd--odd queen together with 37 even--even queens. -/
theorem orthodox_split (ev : EvenTight)
    {qs : List Cell} (hb : Legal 75 qs) (dom : Dominates 75 qs) (hk : qs.length = 38)
    (orth : (vc qs 0 = 0 ∨ vc qs 1 = 0) ∧ (vr qs 0 = 0 ∨ vr qs 1 = 0)) :
    ((∀ x : Nat, x < 75 → x % 2 = 0 → x ∈ qs.map Prod.fst) ∧
     (∀ y : Nat, y < 75 → y % 2 = 0 → y ∈ qs.map Prod.snd)) ∨
    (∃ ts, (ts = qs ∨ ts = qs.map Prod.swap) ∧ Legal 75 ts ∧ Dominates 75 ts ∧
      ts.length = 38 ∧ (∀ x : Nat, x < 75 → x % 2 = 1 → x ∈ ts.map Prod.fst) ∧
      (∀ y : Nat, y < 75 → y % 2 = 0 → y ∈ ts.map Prod.snd)) ∨
    (∃ q rs, qs.Perm (q :: rs) ∧ Legal 75 (q :: rs) ∧ Dominates 75 (q :: rs) ∧
      rs.length = 37 ∧ Even.Core (rs.map Even.centre) ∧
      (Even.centre q).1 % 2 = 1 ∧ (Even.centre q).2 % 2 = 1) := by
  rcases orth with ⟨hx|hx,hy|hy⟩
  · exact .inl ⟨occupied_class hx,occupied_class hy⟩
  · exact .inr (.inl ⟨qs.map Prod.swap,.inr rfl,
      orthodox_swap hb dom hk (occupied_class hx) (occupied_class hy)⟩)
  · exact .inr (.inl ⟨qs,.inl rfl,hb,dom,hk,occupied_class hx,occupied_class hy⟩)
  · exact .inr (.inr (orthodox_core hb dom hk (orthodox_core_bound ev dom hk hx hy)))

end Queen75
