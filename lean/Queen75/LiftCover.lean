import Queen75.Lift

/-!
The reflection closure gives a 40 by 38 grid. Its columns may include
points outside the original board. Row bounds need no such extension.
The column classes use original parity, so the class of a translated
coordinate x is that of x+t.
-/

namespace Queen75.Lift

open Queen75.Full Queen75.Imbalance
variable {qs : List Cell} {t : Int}

private theorem split (l : List Int) (f : Int → Int) :
    (l.filter (fun x => f x % 2 == 0) ++ l.filter (fun x => f x % 2 == 1)).Perm l := by
  have e : (fun x => !(f x%2 == 0)) = (fun x => f x%2 == 1) := by
    funext x
    rcases (show f x%2 = 0 ∨ f x%2 = 1 by omega) with h|h <;> simp [h]
  have hp := List.filter_append_perm (fun x => f x%2 == 0) l
  rwa [e] at hp

theorem splitX (qs : List Cell) (t : Int) :
    (X qs t 0 ++ X qs t 1).Perm (E qs t) :=
  split (E qs t) (·+t)

theorem splitY (qs : List Cell) :
    (pieceY qs 0 ++ pieceY qs 1).Perm (rows qs) :=
  split (rows qs) id

theorem splitL (qs : List Cell) (t : Int) :
    (pieceL qs t 0 ++ pieceL qs t 1).Perm (J qs t) := by
  unfold pieceL J
  rw [← List.map_append]
  exact (split (diff qs) id).map (·+t)

private theorem split_sum {a b c : List Int} (p : (a ++ b).Perm c) :
    a.sum + b.sum = c.sum := by
  rw [← Even.perm_sum p]
  clear p
  induction a with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,← ih,Int.add_assoc]

theorem row_bounds (qs : List Cell) : ∀ y ∈ pieceY qs 0, -37 ≤ y ∧ y ≤ 37 := by
  intro y hy
  exact ⟨(pieceY_range hy).1,(pieceY_range hy).2.1⟩

theorem Base.row_size (d : Base qs t) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    (pieceY qs i).length = 19 := by
  have e : (pieceY qs i).length = vr qs (1-i).toNat := by
    rw [pieceY,rows,axis,List.filter_map,List.length_map,vr,byParity]
    congr 2
    funext n
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,id_eq,beq_iff_eq]
    omega
  rw [e]
  rcases (show (1-i).toNat=0 ∨ (1-i).toNat=1 by omega) with h|h
  · rw [h,d.r0]
  · rw [h,d.r1]

theorem Base.label_size (d : Base qs t) (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) :
    (pieceL qs t i).length = 19 := by
  have e : (pieceL qs t i).length = (byParity squareSum qs i.toNat).length := by
    rw [pieceL,List.length_map,diff,List.filter_map,List.length_map,byParity]
    congr 2
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,squareSum,beq_iff_eq]
    omega
  rw [e]
  rcases (show i.toNat=0 ∨ i.toNat=1 by omega) with h|h
  · rw [h,d.bal.1]
  · rw [h,d.bal.2.1]

theorem Base.v_odd (d : Base qs t) : (rows qs).sum % 2 = 1 := by
  have m (j : Int) (hj : 0 ≤ j ∧ j ≤ 1) : (pieceY qs j).sum % 2 = j := by
    have h := (homogeneous_residues (p:=j) (xs:=pieceY qs j) (by
      intro y hy
      have := (pieceY_range hy).2.2
      omega)).1
    rw [d.row_size j hj] at h
    omega
  rw [← split_sum (splitY qs)]
  have := m 0 (by decide)
  have := m 1 (by decide)
  omega

theorem Base.column_size (d : Base qs t) (he : (E qs t).length = 40)
    (i : Int) (hi : 0 ≤ i ∧ i ≤ 1) : (X qs t i).length = 20 := by
  have h := (splitX qs t).length_eq
  rw [List.length_append,he] at h
  obtain ⟨k,h0,h1,hl,_⟩ := d.big
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega

theorem symmetricX (qs : List Cell) (t i : Int) : Symmetric (X qs t i) := by
  intro x hx
  obtain ⟨xe,h⟩ := List.mem_filter.mp hx
  have xp := beq_iff_eq.mp h
  exact List.mem_filter.mpr ⟨mirror_symm _ _ xe,beq_iff_eq.mpr (by omega)⟩

theorem Base.product_cover (d : Base qs t) (i j : Int) :
    ZI.Cover (X qs t i) (pieceY qs j) (pieceL qs t ((i+j)%2)) (pieceL qs t ((i+j)%2)) := by
  intro x hx y hy
  obtain ⟨xe,xh⟩ := List.mem_filter.mp hx
  obtain ⟨yr,yh⟩ := List.mem_filter.mp hy
  have := beq_iff_eq.mp xh
  have := beq_iff_eq.mp yh
  rcases d.cov x xe y yr with hd|hs
  · obtain ⟨z,hz,e⟩ := List.mem_map.mp hd
    exact .inl (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr (by omega)⟩,e⟩)
  · obtain ⟨z,hz,e⟩ := List.mem_map.mp hs
    exact .inr (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr (by omega)⟩,e⟩)

theorem Base.abstract_grid (d : Base qs t) (he : (E qs t).length = 40)
    (sl : (J qs t).sum = (rows qs).sum) :
    AbstractGrid (X qs t) (pieceY qs) (pieceL qs t) (rows qs).sum :=
  ⟨fun i j _ _ => d.product_cover i j,
   (splitX qs t).symm.nodup (nd_distinct _),
   (splitY qs).symm.nodup (rows_nd qs),
   d.column_size he,d.row_size,d.label_size,
   fun i _ => symmetricX qs t i,split_sum (splitY qs),(split_sum (splitL qs t)).trans sl⟩

end Queen75.Lift
