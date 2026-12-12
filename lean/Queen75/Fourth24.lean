import Queen75.FourthLPResult

/-!
# Endpoint 24 is impossible in the exceptional families

One direction has no label of magnitude greater than 30. Each of
the seventeen prescribed labels in the other direction consequently
comes from a column of magnitude at most 23. This leaves at least
seven such matching-parity columns. The vacancy pattern leaves six.
-/
namespace Queen75.Large
open Queen75.Four

def compactCount (ts : List Nat) (i : Nat) (p : Int) :=
  ((byParity id ts i).filter (fun t : Nat => decide (-23 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 23))).length

private theorem counted {gs : List Cell} (i j : Nat) (p : Int) (l : Cell → Int)
    (bound : ∀ c ∈ gs, -16 ≤ l c ∧ l c ≤ 16 → -23 ≤ (c.1:Int)-p ∧ (c.1:Int)-p ≤ 23) :
    (cellGroup gs i j).length + ((gs.map l).filter (fun z => decide (-16 ≤ z ∧ z ≤ 16))).length ≤
    gs.length + compactCount (gs.map Prod.fst) i p := by
  induction gs with
  | nil => simp [compactCount,byParity,cellGroup]
  | cons c gs ih =>
    have b := bound c List.mem_cons_self
    have h := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
    simp only [cellGroup,compactCount,byParity,List.map_cons,List.filter_cons,
      id_eq,Bool.and_eq_true,beq_iff_eq,List.length_cons,decide_eq_true_eq] at h ⊢
    by_cases m : c.1%2=i
    · simp only [m,true_and,↓reduceIte,List.filter_cons,List.length_cons,decide_eq_true_eq]
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · simp only [m,false_and,↓reduceIte]
      split <;> (try simp only [List.length_cons]) <;> omega

private theorem seven {qs : List Cell} {i j : Nat} {p : Int}
    (sel : SelectedGrid qs i j) (l : Cell → Int)
    (bound : ∀ c ∈ Spacing.colour qs 1, -16 ≤ l c ∧ l c ≤ 16 →
      -23 ≤ (c.1:Int)-p ∧ (c.1:Int)-p ≤ 23)
    (small : kernelLabels ⊆ (Spacing.colour qs 1).map l) :
    7 ≤ compactCount (qs.map Prod.fst) i p := by
  have m : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  have low : 17 ≤ (((Spacing.colour qs 1).map l).filter
      (fun z => decide (-16 ≤ z ∧ z ≤ 16))).length :=
    size_subset (show kernelLabels.Nodup by decide)
      (fun z hz => List.mem_filter.mpr ⟨small hz,decide_eq_true (m _ hz)⟩)
  have sg : (Spacing.colour qs 1).Sublist qs := List.filter_sublist
  have mono : compactCount ((Spacing.colour qs 1).map Prod.fst) i p ≤
      compactCount (qs.map Prod.fst) i p :=
    (((sg.map Prod.fst).filter fun t => t%2 == i).filter
      fun t : Nat => decide (-23 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 23)).length_le
  have used := counted i j p l bound
  have group := colour_group qs i j
  have := sel.opposite
  rw [show (i+j)%2=1 by omega] at group
  rw [group,sel.matching,(colour_sizes sel).2] at used
  omega

private theorem two_small {u v a b : Int} (hu : -30 ≤ u ∧ u ≤ 30)
    (hv : -30 ≤ v ∧ v ≤ 30) (ne : u ≠ v) (m : u ∈ [a,b]) (n : v ∈ [a,b]) :
    ∀ z ∈ [a,b], -30 ≤ z ∧ z ≤ 30 := by
  intro z hz
  simp at m n hz
  omega

private theorem bounded {d₁ d₂ s₁ s₂ u v : Int} (hu : -30 ≤ u ∧ u ≤ 30)
    (hv : -30 ≤ v ∧ v ≤ 30) (ne : u≠v)
    (h : Outer.ABC 30 u v [d₁,d₂] [s₁,s₂]) :
    (∀ z ∈ [d₁,d₂], -30 ≤ z ∧ z ≤ 30) ∨ (∀ z ∈ [s₁,s₂], -30 ≤ z ∧ z ≤ 30) := by
  rcases h with ⟨a,b⟩|⟨a,b,_⟩|⟨a,b,_⟩
  · exact .inr (two_small hu hv ne a b)
  · exact .inl (two_small (by decide) (by decide) (by decide) a b)
  · exact .inl (two_small (by decide) (by decide) (by decide) a b)

private theorem outer_bound {m n d₁ d₂ s₁ s₂ : Int}
    (h : Outer.Special 24 m n [d₁,d₂] [s₁,s₂]) :
    (∀ z ∈ [d₁,d₂], -30 ≤ z ∧ z ≤ 30) ∨ (∀ z ∈ [s₁,s₂], -30 ≤ z ∧ z ≤ 30) := by
  rcases h with ⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩
  all_goals first
    | exact bounded (by decide) (by decide) (by decide) h
    | exact (bounded (by decide) (by decide) (by decide) h).symm

private theorem abs_bound {l : List Int} {e f : Int} (p : l.Perm (kernelLabels ++ [e,f]))
    (h : ∀ z ∈ [e,f], -30 ≤ z ∧ z ≤ 30) : ∀ z ∈ l, -30 ≤ z ∧ z ≤ 30 := by
  have k : ∀ z ∈ kernelLabels, -30 ≤ z ∧ z ≤ 30 := by decide +kernel
  exact fun z hz => (List.mem_append.mp (p.subset hz)).elim (k z) (h z)

theorem impossible_24 {qs : List Cell} {i j : Nat} {p q m n d₁ d₂ s₁ s₂ : Int}
    (sel : SelectedGrid qs i j) (pi : p%2=i)
    (mx : (Z 24).Perm (m :: sub (axis (cols qs i)) p))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂]))
    (h : Outer.Special 24 m n [d₁,d₂] [s₁,s₂]) : False := by
  let D := fun c : Cell => (c.2:Int)-c.1-(q-p)
  let S := fun c : Cell => (c.2:Int)+c.1-(q+p)
  have dp : ((Spacing.colour qs 1).map D).Perm (kernelLabels ++ [d₁,d₂]) := by
    simpa only [diffAll,sub,List.map_map,Function.comp_def,D] using pd
  have sp : ((Spacing.colour qs 1).map S).Perm (kernelLabels ++ [s₁,s₂]) := by
    simpa only [sumAll,sub,List.map_map,Function.comp_def,S] using ps
  have low : 7 ≤ compactCount (qs.map Prod.fst) i p := by
    rcases outer_bound h with a|a
    · refine seven sel S ?_ (fun z hz => sp.symm.subset (List.mem_append.mpr (.inl hz)))
      intro c hc bc
      have := abs_bound dp a _ (List.mem_map_of_mem hc)
      unfold S at bc
      unfold D at this
      omega
    · refine seven sel D ?_ (fun z hz => dp.symm.subset (List.mem_append.mpr (.inl hz)))
      intro c hc bc
      have := abs_bound sp a _ (List.mem_map_of_mem hc)
      unfold D at bc
      unfold S at this
      omega
  have ij := sel.opposite
  have nd : (qs.map Prod.fst).Nodup ∨ OneRepeat (qs.map Prod.fst) j := by
    rcases sel.profile with r|r|r
    · exact .inl r.2.2.1
    · exact .inr r.2.2.1
    · exact .inl r.2.2.1
  have nn : (byParity id (qs.map Prod.fst) i).Nodup := by
    rcases nd with n|⟨r,xs,hr,_,nx,e⟩
    · exact n.sublist List.filter_sublist
    · have he := e.filter (fun t => t%2 == i)
      rw [List.filter_cons_of_neg (by simp; omega)] at he
      exact he.symm.nodup (nx.sublist List.filter_sublist)
  have incl : (byParity id (qs.map Prod.fst) i).filter
      (fun t : Nat => decide (-23 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 23)) ⊆
      [p.toNat,(p-2).toNat,(p+2).toNat,(p-4).toNat,(p+4).toNat,(p+m).toNat] := by
    intro t ht
    obtain ⟨mem,hp⟩ := List.mem_filter.mp ht
    obtain ⟨mt,et⟩ := List.mem_filter.mp mem
    simp at hp et
    by_cases a : -4 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 4
    · simp; omega
    have mem : (t:Int)-p ∈ Z 24 := by
      simp [Z,Radii.signs]
      omega
    rcases List.mem_cons.mp (mx.subset mem) with z|z
    · simp; omega
    · rw [mem_sub,Int.sub_add_cancel] at z
      obtain ⟨u,hu,e⟩ := List.mem_map.mp z
      exact ((vacant_mem.mp (List.mem_filter.mp hu).1).2 ((show t=u by omega) ▸ mt)).elim
  have upper : compactCount (qs.map Prod.fst) i p ≤ 6 :=
    size_subset (nn.sublist List.filter_sublist) incl
  omega

end Queen75.Large

namespace Queen75.Large
open Queen75.Four
def residualEnds : List Nat := [26,28,30,32,34,36]
def Residual (qs : List Cell) (i j : Nat) (p q : Int) : Prop :=
  ∃ A ∈ residualEnds, ∃ m n d₁ d₂ s₁ s₂ : Int,
    (Z A).Perm (m :: sub (axis (cols qs i)) p) ∧
    (Z A).Perm (n :: sub (axis (rows qs j)) q) ∧
    (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]) ∧
    (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂]) ∧
    Outer.Special A m n [d₁,d₂] [s₁,s₂]


theorem ExceptionalBand.residual {qs : List Cell} {i j : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (pi : p%2=i) (b : ExceptionalBand qs i j p q) :
    Residual qs i j p q := by
  obtain ⟨A,hA,m,n,d₁,d₂,s₁,s₂,mx,my,pd,ps,h⟩ := b
  change A ∈ 24 :: residualEnds at hA
  rcases List.mem_cons.mp hA with rfl|ha
  · exact (impossible_24 sel pi mx pd ps h).elim
  · exact ⟨A,ha,m,n,d₁,d₂,s₁,s₂,mx,my,pd,ps,h⟩

end Queen75.Large
