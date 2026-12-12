import Queen75.FourthRemaining

/-!
# Degree bounds for the spacing-three shapes

At fixed absolute difference k in the product W × V the opposite
sums are distinct nonmultiples of three. Each yields a point with
difference +k and a point with difference -k in the two orientations
of the product. Two missing lines can lose at most two of these sums
for either fixed difference. If both signs of 42 are absent, the first
orientation alone loses at most one sum.
-/
namespace Queen75.Large.Paired
open Queen75.Radii (signs mem_signs)
open Queen75.Spacing (nr res)

def dense := remaining.take 19

structure Degree (w v : List Int) (k : Int) (n : Nat) : Prop where
  witness : ∃ us : List Int, us.Nodup ∧ us.length = n ∧
    ∀ z ∈ us, z%3 ≠ 0 ∧ ∃ x ∈ w, ∃ y ∈ v, z = y+x ∧ (y-x = k ∨ y-x = -k)

structure Sparse (w v : List Int) : Prop where
  width : ∀ x ∈ w, -37 ≤ x ∧ x ≤ 37
  six : Degree w v 6 18
  eighteen : Degree w v 18 14
  thirty : Degree w v 30 10
  last : Degree w v 42 6

private def edges (w v : List Int) (k : Int) : List (Int × Int) :=
  w.flatMap fun x => ([x-k,x+k].filter v.contains).map (fun y => (x,y))

private def checkDegree (w v : List Int) (k : Int) (n : Nat) : Bool :=
  let us := (edges w v k).map (fun a => a.2+a.1)
  decide (us.Nodup ∧ us.length = n ∧ ∀ u ∈ us, u%3 ≠ 0)

private theorem degree_ok {w v : List Int} {k : Int} {n : Nat}
    (c : checkDegree w v k n = true) : Degree w v k n := by
  unfold checkDegree at c
  dsimp only at c
  obtain ⟨nd,len,non⟩ := of_decide_eq_true c
  refine ⟨_,nd,len,?_⟩
  intro z hz
  refine ⟨non _ hz,?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,mem⟩ := List.mem_filter.mp hy
  refine ⟨x,hx,y,List.contains_iff_mem.mp mem,rfl,?_⟩
  simp at e
  omega

private def check (r : Triple) : Bool :=
  let w := signs r.1
  let v := signs r.2.1
  ((dense.contains r && r.2.2 == [4,8,12,16]) ||
  (r.2.2 == [12,24,36,48] && decide (∀ x ∈ w, -37 ≤ x ∧ x ≤ 37) &&
    checkDegree w v 6 18 && checkDegree w v 18 14 &&
    checkDegree w v 30 10 && checkDegree w v 42 6))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem verified : remaining.all check = true := by decide +kernel

theorem alternatives {ws vs ks : List Nat} (m : (ws,vs,ks) ∈ remaining) :
    ((ws,vs,ks) ∈ dense ∧ ks = [4,8,12,16]) ∨
    (ks = [12,24,36,48] ∧ Sparse (signs ws) (signs vs)) := by
  have c := List.all_eq_true.mp verified _ m
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    decide_eq_true_eq] at c
  rcases c with h | ⟨⟨⟨⟨⟨e,b⟩,a⟩,d⟩,f⟩,g⟩
  · exact .inl h
  · exact .inr ⟨e,b,degree_ok a,degree_ok d,degree_ok f,degree_ok g⟩

structure Partial (w v d s : List Int) (g h : Int) : Prop where
  first : ∀ x ∈ w, ∀ y ∈ v, y = h ∨ y-x ∈ d ∨ y+x ∈ s
  second : ∀ x ∈ v, ∀ y ∈ w, x = g ∨ y = h ∨ y-x ∈ d ∨ y+x ∈ s

variable {w v d s : List Int} {g h k : Int} {n : Nat}

theorem Partial.flip (a : Partial w v d s g h)
    (sw : Imbalance.Symmetric w) (sv : Imbalance.Symmetric v) :
    Partial w v s d (-g) h := by
  constructor
  · intro x hx y hy
    have b := a.first _ (sw x hx) y hy
    rw [show y-(-x)=y+x by omega, show y+(-x)=y-x by omega] at b
    exact b.imp_right Or.symm
  · intro x hx y hy
    have b := a.second _ (sv x hx) y hy
    rw [show y-(-x)=y+x by omega, show y+(-x)=y-x by omega] at b
    exact b.imp (fun e => by omega) (fun m => m.imp_right Or.symm)

private def other (l : List Int) := l.filter fun z => !(z%3 == 0)

private theorem account (l : List Int) : nr 0 l + (other l).length = l.length :=
  length_partition l (fun z => z%3 == 0)

theorem Partial.force (a : Partial w v d s g h) (b : Degree w v k n)
    (sl : s.length = 10) (high : 12 < n + nr 0 s) : k ∈ d ∧ -k ∈ d := by
  obtain ⟨us,nd,len,f⟩ := b.witness
  have main (t : Int) (ht : t=k ∨ t= -k) : t ∈ d := by
    apply Classical.byContradiction
    intro miss
    have sub : us ⊆ (2*h-t)::(2*g+t)::other s := by
      intro z hz
      obtain ⟨nz,x,hx,y,hy,rfl,alt⟩ := f _ hz
      have mem (hm : y+x ∈ s) : y+x ∈ other s := List.mem_filter.mpr ⟨hm,by simp [nz]⟩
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
    have := account s
    have t := size_subset nd sub
    rw [List.length_cons,List.length_cons] at t
    omega
  exact ⟨main _ (.inl rfl),main _ (.inr rfl)⟩

private theorem Partial.one_of_last (a : Partial w v d s g h) (b : Sparse w v)
    (sl : s.length = 10) (six : 6 ≤ nr 0 s) : 42 ∈ d ∨ -42 ∈ d := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨us,nd,len,f⟩ := b.last.witness
  let z₀ := if 0 ≤ h then 2*h-42 else 2*h+42
  have sub : us ⊆ z₀ :: other s := by
    intro z hz
    obtain ⟨nz,x,hx,y,hy,rfl,alt⟩ := f _ hz
    rw [List.mem_cons]
    rcases a.first x hx y hy with m|m|m
    · have := b.width x hx
      left
      unfold z₀
      split <;> omega
    · rcases alt with e|e <;> rw [e] at m
      · exact (miss (.inl m)).elim
      · exact (miss (.inr m)).elim
    · exact .inr (List.mem_filter.mpr ⟨m,by simp [nz]⟩)
  have := account s
  have t := size_subset nd sub
  rw [List.length_cons] at t
  omega

private theorem Partial.four (a : Partial w v d s g h) (b : Sparse w v)
    (sl : s.length = 10) : 4 ≤ nr 0 d := by
  have ⟨x,y⟩ := a.force b.six sl (by omega)
  have ⟨z,u⟩ := a.force b.eighteen sl (by omega)
  have sub : [6,-6,18,-18] ⊆ res 0 d := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption,by decide⟩
  exact size_subset (by decide) sub


private def sixLabels : List Int := [6,-6,18,-18,30,-30]

private theorem Partial.six (a : Partial w v d s g h) (b : Sparse w v)
    (sl : s.length = 10) (four : 4 ≤ nr 0 s) :
    sixLabels ⊆ res 0 d ∧ 6 ≤ nr 0 d := by
  have ⟨x,y⟩ := a.force b.six sl (by omega)
  have ⟨z,u⟩ := a.force b.eighteen sl (by omega)
  have ⟨v,w⟩ := a.force b.thirty sl (by omega)
  have sub : sixLabels ⊆ res 0 d := by
    intro k hk
    simp [sixLabels] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption,by decide⟩
  exact ⟨sub,size_subset (by decide) sub⟩

private theorem Partial.seven (a : Partial w v d s g h) (b : Sparse w v)
    (sl : s.length = 10) (six : 6 ≤ nr 0 s) : 7 ≤ nr 0 d := by
  have sub := (a.six b sl (by omega)).1
  rcases a.one_of_last b sl six with h|h
  · have m : 42 ∈ res 0 d := List.mem_filter.mpr ⟨h,by decide⟩
    have sub' : 42 :: sixLabels ⊆ res 0 d := List.cons_subset.mpr ⟨m,sub⟩
    exact size_subset (by decide) sub'
  · have m : -42 ∈ res 0 d := List.mem_filter.mpr ⟨h,by decide⟩
    have sub' : -42 :: sixLabels ⊆ res 0 d := List.cons_subset.mpr ⟨m,sub⟩
    exact size_subset (by decide) sub'

private theorem Partial.eight (a : Partial w v d s g h) (b : Sparse w v)
    (sl : s.length = 10) (seven : 7 ≤ nr 0 s) : 8 ≤ nr 0 d := by
  have sub := (a.six b sl (by omega)).1
  have ⟨x,y⟩ := a.force b.last sl (by omega)
  have m : 42 ∈ res 0 d := List.mem_filter.mpr ⟨x,by decide⟩
  have n : -42 ∈ res 0 d := List.mem_filter.mpr ⟨y,by decide⟩
  have sub' : 42 :: -42 :: sixLabels ⊆ res 0 d :=
    List.cons_subset.mpr ⟨m,List.cons_subset.mpr ⟨n,sub⟩⟩
  exact size_subset (by decide) sub'

theorem Partial.concentration {ws vs : List Nat}
    (a : Partial (signs ws) (signs vs) d s g h) (b : Sparse (signs ws) (signs vs))
    (dl : d.length = 10) (sl : s.length = 10) : 8 ≤ nr 0 d ∧ 8 ≤ nr 0 s := by
  have sym (zs : List Nat) : Imbalance.Symmetric (signs zs) := by
    intro z hz
    obtain ⟨u,hu,e⟩ := mem_signs.mp hz
    exact mem_signs.mpr ⟨u,hu,by omega⟩
  have a' := a.flip (sym _) (sym _)
  have d6 := (a.six b sl (a'.four b dl)).2
  have s6 := (a'.six b dl (a.four b sl)).2
  exact ⟨a.eight b sl (a'.seven b dl d6),a'.eight b dl (a.seven b sl s6)⟩

end Queen75.Large.Paired
