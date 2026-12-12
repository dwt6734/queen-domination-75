import Queen75.FourthDegrees

/-!
# Eight forced labels in each direction

Count only the point pairs with both coordinates of the same sign.
Their sums have strictly larger magnitude than their differences.
The two holes can spoil at most two sums for a fixed signed difference.
For the pair of signs of 14 together the first orientation loses at
most one, since the same-sign part of the first axis has span 16.
-/
namespace Queen75.Large.Paired
open Queen75.Radii (signs mem_signs)

def core : List Int := [-14,-10,-6,-2,2,6,10,14]

private structure Away (w v : List Int) (k : Int) (n : Nat) : Prop where
  witness : ∃ us : List Int, us.Nodup ∧ us.length = n ∧
    ∀ z ∈ us, k.natAbs < z.natAbs ∧ ∃ x ∈ w, ∃ y ∈ v, z = y+x ∧ (y-x = k ∨ y-x = -k)

private structure Shape (w v : List Int) : Prop where
  span : ∀ x ∈ w, ∀ y ∈ w, (0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0) → x-y ≤ 16
  two : Away w v 2 18
  six : Away w v 6 14
  ten : Away w v 10 10
  last : Away w v 14 6

private def pairs (w v : List Int) (k : Int) : List (Int × Int) :=
  w.flatMap fun x => ([x-k,x+k].filter (fun y => v.contains y &&
    decide (k.natAbs < (y+x).natAbs))).map (fun y => (x,y))

private def checkAway (w v : List Int) (k : Int) (n : Nat) : Bool :=
  let us := (pairs w v k).map (fun a => a.2+a.1)
  decide (us.Nodup ∧ us.length = n)

private theorem away_ok {w v : List Int} {k : Int} {n : Nat}
    (c : checkAway w v k n = true) : Away w v k n := by
  unfold checkAway at c
  dsimp only at c
  obtain ⟨nd,len⟩ := of_decide_eq_true c
  refine ⟨_,nd,len,?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,mem⟩ := List.mem_filter.mp hy
  obtain ⟨mv,away⟩ := Bool.and_eq_true_iff.mp mem
  refine ⟨of_decide_eq_true away,x,hx,y,List.contains_iff_mem.mp mv,rfl,?_⟩
  simp at e
  omega

private def checkShape (r : Triple) : Bool :=
  let w := signs r.1
  let v := signs r.2.1
  decide (∀ x ∈ w, ∀ y ∈ w, (0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0) → x-y ≤ 16) &&
  checkAway w v 2 18 && checkAway w v 6 14 &&
    checkAway w v 10 10 && checkAway w v 14 6

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem verifiedShape : ((dense.drop 2).take 16).all checkShape = true := by decide +kernel

private theorem shape {ws vs ks : List Nat} (m : (ws,vs,ks) ∈ (dense.drop 2).take 16) :
    Shape (signs ws) (signs vs) := by
  have c := List.all_eq_true.mp verifiedShape _ m
  simp only [checkShape,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨b,a⟩,d⟩,f⟩,g⟩ := c
  exact ⟨b,away_ok a,away_ok d,away_ok f,away_ok g⟩

variable {w v d s : List Int} {g h k : Int} {n : Nat}

private def far (k : Int) (l : List Int) := l.filter (fun z => decide (k.natAbs < z.natAbs))
private def near (k : Int) (l : List Int) := l.filter (fun z => !decide (k.natAbs < z.natAbs))

private theorem total (k : Int) (l : List Int) :
    (far k l).length + (near k l).length = l.length :=
  length_partition l (fun z => decide (k.natAbs < z.natAbs))

private theorem Partial.away (a : Partial w v d s g h) (b : Away w v k n)
    (sl : s.length = 10) (high : 12 < n + (near k s).length) : k ∈ d ∧ -k ∈ d := by
  obtain ⟨us,nd,len,f⟩ := b.witness
  have main (t : Int) (ht : t=k ∨ t= -k) : t ∈ d := by
    apply Classical.byContradiction
    intro miss
    have sub : us ⊆ (2*h-t)::(2*g+t)::far k s := by
      intro z hz
      obtain ⟨nz,x,hx,y,hy,rfl,alt⟩ := f _ hz
      have mem (hm : y+x ∈ s) : y+x ∈ far k s := List.mem_filter.mpr ⟨hm,decide_eq_true nz⟩
      rw [List.mem_cons,List.mem_cons]
      rcases show y-x=t ∨ x-y=t by omega with e|e
      · have h1 := a.first x hx y hy
        rw [e] at h1
        rcases h1 with m|m|m
        · exact .inl (by omega)
        · contradiction
        · exact .inr (.inr (mem m))
      · have h2 := a.second y hy x hx
        rw [e,Int.add_comm x y] at h2
        rcases h2 with m|m|m|m
        · exact .inr (.inl (by omega))
        · exact .inl (by omega)
        · contradiction
        · exact .inr (.inr (mem m))
    have := total k s
    have t := size_subset nd sub
    rw [List.length_cons,List.length_cons] at t
    omega
  exact ⟨main _ (.inl rfl),main _ (.inr rfl)⟩


private theorem single_loss (b : Shape w v) (h : Int) :
    ∃ z, ∀ x ∈ w, 14 < (h+x).natAbs → h-x = 14 ∨ h-x = -14 → h+x = z := by
  by_cases c : ∃ u ∈ w, 14 < (h+u).natAbs ∧ (h-u = 14 ∨ h-u = -14)
  · obtain ⟨u,hu,lo,eq⟩ := c
    refine ⟨h+u,?_⟩
    intro x hx lx ex
    have := b.span x hx u hu (by omega)
    have := b.span u hu x hx (by omega)
    omega
  · exact ⟨0,fun x hx lx ex => (c ⟨x,hx,lx,ex⟩).elim⟩

private theorem Partial.one14 (a : Partial w v d s g h) (b : Shape w v)
    (sl : s.length = 10) (six : 6 ≤ (near 14 s).length) : 14 ∈ d ∨ -14 ∈ d := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨us,nd,len,f⟩ := b.last.witness
  obtain ⟨z₀,zval⟩ := single_loss b h
  have sub : us ⊆ z₀ :: far 14 s := by
    intro z hz
    obtain ⟨nz,x,hx,y,hy,rfl,alt⟩ := f _ hz
    rw [List.mem_cons]
    rcases a.first x hx y hy with m|m|m
    · subst y
      exact .inl (zval x hx nz alt)
    · rcases alt with e|e <;> rw [e] at m
      · exact (miss (.inl m)).elim
      · exact (miss (.inr m)).elim
    · exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true nz⟩)
  have := total 14 s
  have t := size_subset nd sub
  rw [List.length_cons] at t
  omega

private theorem Partial.core4 (a : Partial w v d s g h) (b : Shape w v)
    (sl : s.length = 10) : 4 ≤ (near 10 d).length := by
  have ⟨x,y⟩ := a.away b.two sl (by omega)
  have ⟨z,u⟩ := a.away b.six sl (by omega)
  have sub : [2,-2,6,-6] ⊆ near 10 d := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption,by decide⟩
  exact size_subset (by decide) sub

private def inner : List Int := [2,-2,6,-6,10,-10]

private theorem Partial.core6 (a : Partial w v d s g h) (b : Shape w v)
    (sl : s.length = 10) (four : 4 ≤ (near 10 s).length) :
    inner ⊆ near 14 d ∧ 6 ≤ (near 14 d).length := by
  have ⟨x,y⟩ := a.away b.two sl (by omega)
  have ⟨z,u⟩ := a.away b.six sl (by omega)
  have ⟨v,w⟩ := a.away b.ten sl (by omega)
  have sub : inner ⊆ near 14 d := by
    intro k hk
    simp [inner] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption,by decide⟩
  exact ⟨sub,size_subset (by decide) sub⟩

private theorem Partial.core7 (a : Partial w v d s g h) (b : Shape w v)
    (sl : s.length = 10) (innerD : inner ⊆ near 14 d) (six : 6 ≤ (near 14 s).length) :
    7 ≤ (near 14 d).length := by
  rcases a.one14 b sl six with h|h
  · have m : 14 ∈ near 14 d := List.mem_filter.mpr ⟨h,by decide⟩
    have sub' : 14 :: inner ⊆ near 14 d := List.cons_subset.mpr ⟨m,innerD⟩
    exact size_subset (by decide) sub'
  · have m : -14 ∈ near 14 d := List.mem_filter.mpr ⟨h,by decide⟩
    have sub' : -14 :: inner ⊆ near 14 d := List.cons_subset.mpr ⟨m,innerD⟩
    exact size_subset (by decide) sub'

private theorem Partial.core8 (a : Partial w v d s g h) (b : Shape w v)
    (sl : s.length = 10) (innerD : inner ⊆ near 14 d) (seven : 7 ≤ (near 14 s).length) :
    core ⊆ d := by
  have ⟨x,y⟩ := a.away b.last sl (by omega)
  have sub : 14 :: -14 :: inner ⊆ d :=
    List.cons_subset.mpr ⟨x,List.cons_subset.mpr ⟨y,fun _ m => (List.mem_filter.mp (innerD m)).1⟩⟩
  exact List.Subset.trans (show core ⊆ 14 :: -14 :: inner by decide) sub

theorem Partial.force_core {ws vs : List Nat}
    (a : Partial (signs ws) (signs vs) d s g h)
    (row : (ws,vs,[4,8,12,16]) ∈ (dense.drop 2).take 16)
    (dl : d.length = 10) (sl : s.length = 10) : core ⊆ d ∧ core ⊆ s := by
  have sym (zs : List Nat) : Imbalance.Symmetric (signs zs) := by
    intro z hz
    obtain ⟨u,hu,e⟩ := mem_signs.mp hz
    exact mem_signs.mpr ⟨u,hu,by omega⟩
  have b := shape row
  have a' := a.flip (sym _) (sym _)
  obtain ⟨ds,d6⟩ := a.core6 b sl (a'.core4 b dl)
  obtain ⟨ss,s6⟩ := a'.core6 b dl (a.core4 b sl)
  exact ⟨a.core8 b sl ds (a'.core7 b dl ss d6),a'.core8 b dl ss (a.core7 b sl ds s6)⟩

end Queen75.Large.Paired
