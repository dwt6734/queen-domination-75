import Queen75.FullSymmetry
 
/-! For a 19+19 row split, the integral centre t preserves both column
parities under reflection. Each translated column class still has zero
sum, and each parity grid uses the same labels in both directions. -/

namespace Queen75.Full
def pieceX (qs : List Cell) (t i : Int) := ((cols qs).filter fun x => x%2 == i).map (·-t)
def pieceY (qs : List Cell) (j : Int) := (rows qs).filter fun y => y%2 == j
def pieceL (qs : List Cell) (t k : Int) := ((diff qs).filter fun z => z%2 == k).map (·+t)

variable {qs : List Cell} {r : List Int} {t v : Int}


theorem pieceX_nd (qs : List Cell) (t i : Int) : (pieceX qs t i).Nodup := by
  have nd : ((cols qs).filter fun x => x%2 == i).Nodup :=
    (cols_nd qs).sublist List.filter_sublist
  rw [pieceX,List.Nodup,List.pairwise_map]
  exact nd.imp (by intro x y h e; apply h; omega)

theorem pieceY_nd (qs : List Cell) (j : Int) : (pieceY qs j).Nodup :=
  (rows_nd qs).sublist List.filter_sublist

theorem Data.pieceL_nd (d : Data qs r (2*t) v) (k : Int) :
    (pieceL qs t k).Nodup := by
  have nd := d.symmetry.2.2.1
  rw [centred,List.Nodup,List.pairwise_map] at nd
  have nd' : (diff qs).Nodup := nd.imp (by intro a b h e; subst b; exact h rfl)
  have nf : ((diff qs).filter fun z => z%2 == k).Nodup := nd'.sublist List.filter_sublist
  rw [pieceL,List.Nodup,List.pairwise_map]
  exact nf.imp (by intro x y h e; apply h; omega)

theorem Data.pieceX_symmetry (d : Data qs r (2*t) v) (i : Int) :
    Imbalance.Symmetric (pieceX qs t i) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a1,a2⟩ := List.mem_filter.mp ha
  have a3 := beq_iff_eq.mp a2
  have hh := d.symmetry.1 (38*a-19*(2*t)) (List.mem_map_of_mem a1)
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hh
  exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,beq_iff_eq.mpr (by omega)⟩,by omega⟩

private theorem symmetric_sum {l : List Int} (nd : l.Nodup) (hs : Imbalance.Symmetric l) :
    l.sum = 0 := by
  have sub : l ⊆ l.map Neg.neg :=
    fun x hx => List.mem_map.mpr ⟨-x,hs x hx,Int.neg_neg x⟩
  obtain ⟨w,hp⟩ := Even.extraction _ _ nd sub
  have len := hp.length_eq
  rw [List.length_map,List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil] at hp
  have neg (a : List Int) : (a.map Neg.neg).sum = -a.sum := by
    induction a with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,ih]; omega
  have := Even.perm_sum hp
  rw [neg] at this
  omega

theorem Data.piece_cover (d : Data qs r (2*t) v) (i j : Int) :
    ZI.Cover (pieceX qs t i) (pieceY qs j) (pieceL qs t ((i+j)%2))
      (pieceL qs t ((i+j)%2)) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ax,ap⟩ := List.mem_filter.mp ha
  obtain ⟨ay,aq⟩ := List.mem_filter.mp hy
  have px := beq_iff_eq.mp ap
  have py := beq_iff_eq.mp aq
  rcases d.common_cover (38*a-19*(2*t)) (List.mem_map_of_mem ax)
      (38*y-v) (List.mem_map_of_mem ay) with hd|hs
  · obtain ⟨z,hz,e⟩ := List.mem_map.mp hd
    exact .inl (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr (by omega)⟩,by omega⟩)
  · obtain ⟨z,hz,e⟩ := List.mem_map.mp hs
    exact .inr (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,beq_iff_eq.mpr (by omega)⟩,by omega⟩)

private theorem axis_count (xs : List Nat) {i : Int} (hi : 0 ≤ i ∧ i ≤ 1) :
    ((axis xs).filter fun x => x%2 == i).length = (byParity id xs (1-i).toNat).length := by
  rw [axis,List.filter_map,List.length_map,byParity]
  congr 2
  funext n
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,id_eq,beq_iff_eq]
  omega

private theorem label_count (qs : List Cell) {i : Int} (hi : 0 ≤ i ∧ i ≤ 1) :
    ((diff qs).filter fun z => z%2 == i).length = (byParity squareSum qs i.toNat).length := by
  rw [diff,List.filter_map,List.length_map,byParity]
  congr 2
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,squareSum,beq_iff_eq]
  omega

theorem Data.pieces (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) (i j : Int)
    (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    ZI.Cover (pieceX qs t i) (pieceY qs j) (pieceL qs t ((i+j)%2)) (pieceL qs t ((i+j)%2)) ∧
    (pieceX qs t i).Nodup ∧ (pieceY qs j).Nodup ∧ (pieceL qs t ((i+j)%2)).Nodup ∧
    (pieceX qs t i).length = 20 ∧ (pieceY qs j).length = 19 ∧
    (pieceL qs t ((i+j)%2)).length = 19 ∧ (pieceX qs t i).sum = 0 := by
  obtain ⟨x0,x1,_⟩ := d.parity dom b
  refine ⟨d.piece_cover i j,pieceX_nd _ _ _,pieceY_nd _ _,d.pieceL_nd _,?_,?_,?_,
    symmetric_sum (pieceX_nd _ _ _) (d.pieceX_symmetry i)⟩
  · rw [pieceX,List.length_map,cols,axis_count _ hi]
    change vc qs (1-i).toNat = 20
    rcases (show (1-i).toNat = 0 ∨ (1-i).toNat = 1 by omega) with e|e
    · rw [e,x0]
    · rw [e,x1]
  · rw [pieceY,rows,axis_count _ hj]
    change vr qs (1-j).toNat = 19
    rcases (show (1-j).toNat = 0 ∨ (1-j).toNat = 1 by omega) with e|e
    · rw [e,r0]
    · rw [e,r1]
  · rw [pieceL,List.length_map,label_count _ (by omega)]
    rcases (show ((i+j)%2).toNat = 0 ∨ ((i+j)%2).toNat = 1 by omega) with e|e
    · rw [e,b.1]
    · rw [e,b.2.1]

end Queen75.Full
