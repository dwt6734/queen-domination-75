import Queen75.FourthShape

/-!
# Common small labels and a stronger lower endpoint

Once the two lists each contain the seventeen even labels from -16
through 16, at most four queens of this colour can have a coordinate
outside [-16,16]. At least five of the nine matching queens therefore
have small first coordinates. Endpoint 22 would leave only the origin,
the two offsets ±2 and the deleted point available for these columns.
-/
namespace Queen75.Large
open Queen75.Four Queen75.Imbalance
open Queen75.Radii (signs)

def kernelLabels : List Int := [-16,-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14,16]

def diffAll (qs : List Cell) (p q : Int) :=
  sub ((Spacing.colour qs 1).map fun c => (c.2:Int)-c.1) (q-p)

def sumAll (qs : List Cell) (p q : Int) :=
  sub ((Spacing.colour qs 1).map fun c => (c.2:Int)+c.1) (q+p)

def SmallLabels (qs : List Cell) (p q : Int) :=
  kernelLabels ⊆ diffAll qs p q ∧ kernelLabels ⊆ sumAll qs p q

namespace Paired

private theorem expand {d s l : List Int}
    (p : d.Perm (0 :: signs [4,8,12,16])) (j : [-14,-10,-6,-2,2,6,10,14] ⊆ s)
    (x : d ⊆ l) (y : s ⊆ l) : kernelLabels ⊆ l := by
  have h : ∀ z ∈ kernelLabels, z ∈ 0 :: signs [4,8,12,16] ∨
      z ∈ ([-14,-10,-6,-2,2,6,10,14] : List Int) := by decide +kernel
  intro z hz
  exact (h _ hz).elim (fun m => x (p.symm.subset m)) (fun m => y (j m))

private theorem part {l : List Int} {k r : Int} : sub (Four.pick l r) k ⊆ sub l k := by
  intro z hz
  exact mem_sub.mpr (List.mem_filter.mp (mem_sub.mp hz)).1

variable {qs : List Cell} {a b : Nat} {p q : Int}

theorem nine_labels
    (d : (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (s : (sub (S qs a b) (q+p)).Perm (0 :: signs [4,8,12,16]))
    (f : [-14,-10,-6,-2,2,6,10,14] ⊆ sub (F qs a b) (q-p))
    (g : [-14,-10,-6,-2,2,6,10,14] ⊆ sub (G qs a b) (q+p)) :
    SmallLabels qs p q :=
  ⟨expand d f part part, expand s g part part⟩

theorem ten_labels
    (f : (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (g : (sub (G qs a b) (q+p)).Perm (0 :: signs [4,8,12,16]))
    (d : [-14,-10,-6,-2,2,6,10,14] ⊆ sub (D qs a b) (q-p))
    (s : [-14,-10,-6,-2,2,6,10,14] ⊆ sub (S qs a b) (q+p)) :
    SmallLabels qs p q :=
  ⟨expand f d part part, expand g s part part⟩

private def narrowCount (l : List Int) := (l.filter fun z => decide (-16 ≤ z ∧ z ≤ 16)).length

private theorem at_least {l : List Int} (h : kernelLabels ⊆ l) : 17 ≤ narrowCount l := by
  have m : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  exact size_subset (show kernelLabels.Nodup by decide)
    (fun z hz => List.mem_filter.mpr ⟨h hz,decide_eq_true (m _ hz)⟩)

def nearColumns (xs : List Nat) (i : Nat) (p : Int) :=
  ((byParity id xs i).filter (fun t : Nat => decide (-16 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 16))).length

private theorem units (gs : List Cell) (i j : Nat) (p q : Int) :
    (cellGroup gs i j).length +
      narrowCount (sub (gs.map fun c => (c.2:Int)-c.1) (q-p)) +
      narrowCount (sub (gs.map fun c => (c.2:Int)+c.1) (q+p)) ≤
    2*gs.length + nearColumns (gs.map Prod.fst) i p := by
  induction gs with
  | nil => simp [narrowCount,nearColumns,byParity,cellGroup,sub]
  | cons c gs ih =>
    simp only [cellGroup,narrowCount,nearColumns,byParity,sub,List.map_cons,List.filter_cons,
      id_eq,Bool.and_eq_true,beq_iff_eq,List.length_cons,decide_eq_true_eq] at ih ⊢
    by_cases m : c.1%2=i
    · simp only [m,true_and,↓reduceIte,List.filter_cons,List.length_cons,decide_eq_true_eq]
      split <;> split <;> split <;> split <;>
        (try simp only [List.length_cons]) <;> omega
    · simp only [m,false_and,↓reduceIte]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem five_columns {i j : Nat} (sel : SelectedGrid qs i j) (h : SmallLabels qs p q) :
    5 ≤ nearColumns (qs.map Prod.fst) i p := by
  have sg : (Spacing.colour qs 1).Sublist qs := List.filter_sublist
  have mono : nearColumns ((Spacing.colour qs 1).map Prod.fst) i p ≤
      nearColumns (qs.map Prod.fst) i p :=
    (((sg.map Prod.fst).filter fun t => t%2 == i).filter
      fun t : Nat => decide (-16 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 16)).length_le
  have used := units (Spacing.colour qs 1) i j p q
  have group := colour_group qs i j
  have := sel.opposite
  rw [show (i+j)%2=1 by omega] at group
  rw [group,sel.matching,(colour_sizes sel).2] at used
  change 9 + narrowCount (diffAll qs p q) + narrowCount (sumAll qs p q) ≤
    2*19 + nearColumns ((Spacing.colour qs 1).map Prod.fst) i p at used
  have := at_least h.1
  have := at_least h.2
  omega

theorem no_twenty_two {i j : Nat} (sel : SelectedGrid qs i j)
    (pi : (p-i)%2=0) (h : SmallLabels qs p q) (v : Vacancies qs i j p q 22) : False := by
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
  obtain ⟨x,px⟩ := v.1
  have incl : (byParity id (qs.map Prod.fst) i).filter
      (fun t : Nat => decide (-16 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 16)) ⊆
      [p.toNat,(p-2).toNat,(p+2).toNat,(p+x).toNat] := by
    intro t ht
    obtain ⟨m,hp⟩ := List.mem_filter.mp ht
    obtain ⟨mt,et⟩ := List.mem_filter.mp m
    simp at hp et
    by_cases a : -2 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 2
    · simp; omega
    have mem : (t:Int)-p ∈ Z 22 := by
      simp [Z,signs]
      omega
    rcases List.mem_cons.mp (px.subset mem) with z|z
    · simp; omega
    · rw [mem_sub,Int.sub_add_cancel] at z
      obtain ⟨u,hu,e⟩ := List.mem_map.mp z
      exact ((vacant_mem.mp (List.mem_filter.mp hu).1).2 ((show t=u by omega) ▸ mt)).elim
  have upper : nearColumns (qs.map Prod.fst) i p ≤ 4 :=
    size_subset (nn.sublist List.filter_sublist) incl
  have := five_columns sel h
  omega

end Paired
end Queen75.Large
