import Queen75.Lift

/-!
# Reflecting all vacant columns from one class of twenty

The two 20 by 19 products have the same column mean. Each supplies
a permutation of its colour's two diagonal lists, so that reflection
about this integral mean preserves the entire vacant grid. The selected
class of twenty gains no points from the reflection.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Imbalance

private theorem partition_colours (qs : List Cell) (i : Nat) :
    (BoardReflection.groupAt qs i 0 ++ BoardReflection.groupAt qs i 1).Perm qs := by
  let p := fun q => squareSum q%2 == (i+0)%2
  have eq : (fun q => !p q) = (fun q => squareSum q%2 == (i+1)%2) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [p,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    omega
  have h := List.filter_append_perm p qs
  rw [eq] at h
  exact h

private theorem class_labels {gs : List Cell} {xs ys : List Nat} {t : Int}
    (h : BoardReflection.Axis xs ys gs t) : (J gs t).Perm (K gs t) := by
  have e₁ : J gs t = BoardReflection.diff gs t 0 := by
    simp only [J,diff,BoardReflection.diff,Spacing.D,List.map_map,
      Function.comp_def,Spacing.move,Spacing.shift]
    exact List.map_congr_left (by intro q hq; omega)
  have e₂ : K gs t = BoardReflection.plus gs t 0 := by
    simp only [K,plus,BoardReflection.plus,Spacing.S,List.map_map,
      Function.comp_def,Spacing.move,Spacing.shift]
    exact List.map_congr_left (by intro q hq; omega)
  rw [e₁,e₂]
  exact h.labels 0

private theorem join_labels {gs hs qs : List Cell} {t : Int}
    (part : (gs ++ hs).Perm qs) (g : (J gs t).Perm (K gs t))
    (h : (J hs t).Perm (K hs t)) : (J qs t).Perm (K qs t) := by
  have p := (part.symm.map (fun q => (q.2:Int) - q.1)).map (·+t)
  have q := (part.map (fun q => (q.2:Int) + q.1 - 74)).map (·-t)
  rw [List.map_append,List.map_append] at p q
  exact (p.trans (g.append h)).trans q

private theorem label_sum (qs : List Cell) (t : Int) :
    (K qs t).sum - (J qs t).sum = 2*((qX qs).sum - (qs.length:Int)*t) := by
  induction qs with
  | nil => simp [K,J,diff,plus,qX,axis]
  | cons q qs ih =>
    simp only [K,J,diff,plus,qX,axis,List.map_cons,List.sum_cons,
      List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul] at ih ⊢
    omega

private theorem complete_cover {qs : List Cell} {t : Int} (dom : Dominates 75 qs)
    (p : (J qs t).Perm (K qs t)) : ZI.Cover (E qs t) (rows qs) (J qs t) (J qs t) := by
  apply mirror_cover
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  rcases on_grid dom u hu y hy with d|s
  · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact .inr (p.symm.subset (List.mem_map.mpr ⟨_,s,by omega⟩))

private theorem size_bound {qs : List Cell} {t : Int} (hk : qs.length = 38)
    (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (actual : 37 ≤ (cols qs).length)
    (cov : ZI.Cover (E qs t) (rows qs) (J qs t) (J qs t)) :
    (E qs t).length ≤ 40 := by
  have nd : (E qs t).Nodup := nd_distinct _
  have nu : (U qs t).Nodup := by
    rw [U,List.Nodup,List.pairwise_map]
    exact (cols_nd qs).imp (by intro x y h; omega)
  have ub := size_subset nu (show U qs t ⊆ E qs t from
    fun _ h => mem_mirror.mpr (.inl h))
  rw [U,List.length_map] at ub
  have hl : (rows qs).length = 38 := by
    rw [rows,axis,List.length_map,← parity_lengths id]
    change vr qs 0 + vr qs 1 = 38
    omega
  have hj : (J qs t).length = 38 := by simp [J,diff,hk]
  have b := Spacing.two_directions nd (rows_nd qs) (by omega) (by omega) cov
  omega

/-- The conversion to centred coordinates reverses the parity of a
    board column. Translation by t is accounted for separately. -/
private theorem mem_class {qs : List Cell} {i : Nat} {x t : Int} (hi : i ≤ 1) :
    x ∈ BoardReflection.coords (BoardReflection.columns qs i) t ↔
      x ∈ U qs t ∧ (x+t)%2 = 1-(i:Int) := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩ := List.mem_map.mp h
    obtain ⟨hv,hp⟩ := List.mem_filter.mp hn
    have hp' : n%2 = i := beq_iff_eq.mp hp
    unfold Spacing.shift at e
    exact ⟨List.mem_map.mpr ⟨(n:Int)-37,List.mem_map.mpr ⟨n,hv,rfl⟩,by omega⟩,by omega⟩
  · rintro ⟨h,hp⟩
    obtain ⟨z,hz,ex⟩ := List.mem_map.mp h
    obtain ⟨n,hn,ez⟩ := List.mem_map.mp hz
    have hp' : (n%2 == i) = true := beq_iff_eq.mpr (by omega)
    exact List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨hn,hp'⟩,by unfold Spacing.shift; omega⟩

private theorem class_fixed {qs : List Cell} {i : Nat} {t : Int}
    {ys : List Nat} {gs : List Cell} (hi : i ≤ 1)
    (axis : BoardReflection.Axis (BoardReflection.columns qs i) ys gs t) :
    (X qs t (1-(i:Int))).length = 20 ∧
      ∀ x ∈ X qs t (1-(i:Int)), x ∈ U qs t := by
  let xs := BoardReflection.coords (BoardReflection.columns qs i) t
  have h₁ : xs ⊆ X qs t (1-(i:Int)) := by
    intro z hz
    obtain ⟨hu,hp⟩ := (mem_class hi).mp hz
    exact List.mem_filter.mpr ⟨mem_mirror.mpr (.inl hu),beq_iff_eq.mpr hp⟩
  have h₂ : X qs t (1-(i:Int)) ⊆ xs := by
    intro z hz
    obtain ⟨he,hp⟩ := List.mem_filter.mp hz
    have hp' := beq_iff_eq.mp hp
    rcases mem_mirror.mp he with h|h
    · exact (mem_class hi).mpr ⟨h,hp'⟩
    · have hm := axis.sym (-z) ((mem_class hi).mpr ⟨h,by omega⟩)
      rwa [Int.neg_neg] at hm
  have nd : (X qs t (1-(i:Int))).Nodup :=
    (show (E qs t).Nodup from nd_distinct _).sublist List.filter_sublist
  have a := size_subset axis.nd h₁
  have b := size_subset nd h₂
  have l : xs.length = 20 := axis.size
  change xs.length ≤ _ at a
  exact ⟨by omega,fun _ hx => ((mem_class hi).mp (h₂ hx)).1⟩

/-- The reflected column grid associated to either choice of the
    twenty original vacant columns. The list of rows is unchanged. -/
theorem lift_any {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (x20 : vc qs 0=20 ∨ vc qs 1=20) : ∃ t, Base qs t := by
  have actual : 37 ≤ (cols qs).length := by
    rw [cols,axis,List.length_map]
    exact (vacancies_38 dom hk).1
  have hh : ∃ i : Nat, i ≤ 1 ∧ vc qs i = 20 :=
    x20.elim (fun h => ⟨0,by decide,h⟩) (fun h => ⟨1,by decide,h⟩)
  obtain ⟨i,hi,hx⟩ := hh
  obtain ⟨t,ax,_⟩ := BoardReflection.board_columns dom bal hx (Nat.le_of_eq r0.symm)
  obtain ⟨u,ay,_⟩ := BoardReflection.board_columns dom bal hx (Nat.le_of_eq r1.symm)
  have ht := ax.lineMean
  have hu := ay.lineMean
  have e : u=t := by omega
  subst u
  have p := join_labels (partition_colours qs i) (class_labels ax) (class_labels ay)
  have cv := complete_cover dom p
  have hm := label_sum qs t
  rw [hk,Even.perm_sum p] at hm
  have one (gs : List Cell) (num : gs.length=19) (perm : (J gs t).Perm (K gs t)) :
      (qX gs).sum = 19*t := by
    have e := label_sum gs t
    rw [num,Even.perm_sum perm] at e
    omega
  have cm : ∀ k : Nat, k ≤ 1 → (qX (Spacing.colour qs k)).sum = 19*t := by
    intro k b
    rcases (show k=(i+0)%2 ∨ k=(i+1)%2 by omega) with rfl|rfl
    · exact one _ ax.num (class_labels ax)
    · exact one _ ay.num (class_labels ay)
  exact ⟨t,ok,dom,hk,bal,r0,r1,x20,size_bound hk r0 r1 actual cv,
    by omega,cm,p,cv,1-(i:Int),by omega,by omega,class_fixed hi ax⟩

theorem lift_board {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) (bal : Balanced19 qs) (r0 : vr qs 0=19) (r1 : vr qs 1=19)
    (x20 : vc qs 0=20 ∨ vc qs 1=20)
    (_actual : (Full.cols qs).length=37 ∨ (Full.cols qs).length=39) : ∃ t, Base qs t :=
  lift_any ok dom hk bal r0 r1 x20

end Queen75.Lift
