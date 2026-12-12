import Queen75.FullPieces

/-!
# First and second moments of the six parity lists

When the vacant column mean t is integral, translate only the first
coordinate by -t. Each difference label then increases by t. The
aggregate identities are independent of the sizes of the individual
parity pieces.
-/
namespace Queen75.Full
open Queen75.Even
variable {qs : List Cell} {r : List Int} {t v : Int}

private theorem split_perm (xs : List Int) :
    (xs.filter (fun x => x%2 == 0) ++ xs.filter (fun x => x%2 == 1)).Perm xs := by
  have e : (fun x : Int => !(x%2 == 0)) = (fun x : Int => x%2 == 1) := by
    funext x
    rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;> simp [hx]
  have p := List.filter_append_perm (fun x => x%2 == 0) xs
  rw [e] at p
  exact p

private theorem split_mapped (xs : List Int) (f : Int → Int) :
    (((xs.filter fun x => x%2 == 0).map f) ++
     ((xs.filter fun x => x%2 == 1).map f)).Perm (xs.map f) := by
  rw [← List.map_append]
  exact (split_perm xs).map f

private theorem sum_join (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Int.add_assoc]

theorem perm_moments {xs ys zs : List Int} (p : (xs ++ ys).Perm zs) :
    xs.sum + ys.sum = zs.sum ∧ sq xs + sq ys = sq zs := by
  refine ⟨(sum_join xs ys).symm.trans (perm_sum p),?_⟩
  unfold sq
  rw [← sum_join,← List.map_append]
  exact perm_sum (p.map _)

theorem sq_translation (xs : List Int) (a : Int) :
    (xs.map (·+a)).sum = xs.sum + (xs.length:Int)*a ∧
    sq (xs.map (·+a)) = sq xs + 2*(a*xs.sum) + (xs.length:Int)*(a*a) := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ] at ih ⊢
    simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_comm x a]
    omega

private theorem corrected_cols (d : Data qs r (2*t) v) :
    sq ((cols qs).map (·-t)) = sq (cols qs) - 40*t*t := by
  have e := (sq_translation (cols qs) (-t)).2
  rw [d.nx,d.sx] at e
  simp only [Int.sub_eq_add_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg,
    Int.mul_assoc,Int.mul_left_comm t 20,Int.mul_left_comm t 2] at e ⊢
  omega

/-- Splitting preserves the row moment. Correcting the 38 labels and
    40 columns accounts for their shifts in the remaining moments. -/
theorem Data.accounting (d : Data qs r (2*t) v) :
    (pieceY qs 0).sum + (pieceY qs 1).sum = v ∧
    (pieceL qs t 0).sum + (pieceL qs t 1).sum = v ∧
    sq (pieceX qs t 0) + sq (pieceX qs t 1) = sq (cols qs) - 40*t*t ∧
    sq (pieceY qs 0) + sq (pieceY qs 1) = sq (rows qs) := by
  obtain ⟨sy,ey⟩ := perm_moments (split_perm (rows qs))
  have sl := (perm_moments (split_mapped (diff qs) (·+t))).1
  have ex := (perm_moments (split_mapped (cols qs) (·-t))).2
  have len : (diff qs).length = 38 := by simp [diff,d.length]
  rw [(sq_translation (diff qs) t).1,d.sd,len] at sl
  refine ⟨sy.trans d.sy,sl.trans (by omega),ex.trans (corrected_cols d),ey⟩

private theorem diff_shifted (gs : List Cell) (a : Int) :
    sq ((diff gs).map (·+a)) =
      sq (qX gs) + sq (qY gs) - 2*cross gs + 2*(a*(diff gs).sum) +
        (gs.length:Int)*(a*a) := by
  rw [(sq_translation (diff gs) a).2]
  have hd : sq (diff gs) = sq (qX gs) + sq (qY gs) - 2*cross gs := by
    induction gs with
    | nil => rfl
    | cons p gs ih =>
      have e : (p.2:Int)-(p.1:Int) = ((p.2:Int)-37)-((p.1:Int)-37) := by omega
      simp only [diff,qX,qY,axis,cross,sq,List.map_cons,List.sum_cons] at ih ⊢
      rw [e]
      generalize (p.1:Int)-37 = x
      generalize (p.2:Int)-37 = y
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm y x] at ih ⊢
      omega
  rw [hd,show (diff gs).length = gs.length by simp [diff]]

/-- The full squared sum after translating the columns only. -/
theorem Data.piece_total (d : Data qs r (2*t) v) :
    sq (pieceX qs t 0) + sq (pieceX qs t 1) +
    sq (pieceY qs 0) + sq (pieceY qs 1) +
    sq (pieceL qs t 0) + sq (pieceL qs t 1) =
    70300 + sq r + 4*v*v - 78*t*t := by
  obtain ⟨_,_,ex,ey⟩ := d.accounting
  have el := (perm_moments (split_mapped (diff qs) (·+t))).2
  change sq (pieceL qs t 0) + sq (pieceL qs t 1) = _ at el
  rw [diff_shifted,d.mixed,d.sd,d.length] at el
  have qx := d.ex
  have qy := d.ey
  simp only [Int.mul_assoc,Int.mul_sub,Int.mul_left_comm v 2,
    Int.mul_left_comm t 19,Int.mul_left_comm t 2] at ex el qy ⊢
  omega

/-- Reflection around the integral t preserves each original parity. -/
theorem Data.piece_symmetry (d : Data qs r (2*t) v) (i : Int) :
    Imbalance.Symmetric (pieceX qs t i) := d.pieceX_symmetry i

private theorem axis_range {ts : List Nat} {z : Int} (h : z ∈ axis (vacant 75 ts)) :
    -37 ≤ z ∧ z ≤ 37 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := (vacant_mem.mp hi).1
  omega

theorem Data.pieceX_range (d : Data qs r (2*t) v) {i x : Int}
    (hx : x ∈ pieceX qs t i) : -37 ≤ x ∧ x ≤ 37 ∧ (x+t)%2 = i := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,f⟩ := List.mem_map.mp (d.piece_symmetry i x hx)
  have := axis_range (List.mem_filter.mp hz).1
  have := axis_range (List.mem_filter.mp hw).1
  have := beq_iff_eq.mp (List.mem_filter.mp hz).2
  omega

theorem pieceY_range {j y : Int} (hy : y ∈ pieceY qs j) :
    -37 ≤ y ∧ y ≤ 37 ∧ y%2 = j := by
  have := axis_range (List.mem_filter.mp hy).1
  exact ⟨this.1,this.2,beq_iff_eq.mp (List.mem_filter.mp hy).2⟩

theorem Data.pieceL_range (d : Data qs r (2*t) v) (ok : Legal 75 qs)
    {k z : Int} (hz : z ∈ pieceL qs t k) :
    -75 ≤ z ∧ z ≤ 75 ∧ (z-t)%2 = k := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hw
  have := beq_iff_eq.mp hp
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  obtain ⟨_,_⟩ := ok.2 q hq
  have := d.bh
  omega

/-- For an even number x, x² and 2x agree modulo eight. For an odd
    number, its square is one modulo eight. -/
theorem homogeneous_residues {xs : List Int} {p : Int}
    (h : ∀ x ∈ xs, x%2 = p%2) :
    xs.sum%2 = ((xs.length:Int)*p)%2 ∧
    (p%2=0 → sq xs%8 = (2*xs.sum)%8) ∧
    (p%2=1 → sq xs%8 = (xs.length:Int)%8) := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      List.sum_cons,show sq (x::xs) = x*x+sq xs by rfl]
    have hs : (x*x)%8 = (2*x)%8 ∧ p%2=0 ∨ (x*x)%8 = 1 ∧ p%2=1 := by
      rw [Int.mul_emod]
      have hy : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨
          x%8=6 ∨ x%8=7 := by omega
      rcases hy with e|e|e|e|e|e|e|e <;> rw [e] <;> omega
    omega

/-- Congruences for a 20 by 19 parity grid. The indices i,j,k refer
    to the original column, row, and label parities before translation. -/
theorem Data.piece_congruences (d : Data qs r (2*t) v) (dom : Dominates 75 qs)
    (ok : Legal 75 qs) (b : Balanced19 qs) (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19)
    (i j : Int) (hi : 0 ≤ i ∧ i ≤ 1) (hj : 0 ≤ j ∧ j ≤ 1) :
    let k := (i+j)%2
    sq (pieceX qs t i)%8 = (4*(i-t))%8 ∧
    (pieceY qs j).sum%2 = j ∧
    (pieceL qs t k).sum%2 = (k+t)%2 ∧
    (j=0 → sq (pieceY qs j)%8 = (2*(pieceY qs j).sum)%8) ∧
    (j=1 → sq (pieceY qs j)%8 = 3) ∧
    ((k+t)%2=0 → sq (pieceL qs t k)%8 = (2*(pieceL qs t k).sum)%8) ∧
    ((k+t)%2=1 → sq (pieceL qs t k)%8 = 3) := by
  intro k
  obtain ⟨_,_,_,_,lx,ly,ll,sx⟩ := d.pieces dom b r0 r1 i j hi hj
  change (pieceL qs t k).length = 19 at ll
  have x := homogeneous_residues (xs:=pieceX qs t i) (p:=i-t) (by
    intro z hz
    have := d.pieceX_range hz
    omega)
  have y := homogeneous_residues (xs:=pieceY qs j) (p:=j) (by
    intro z hz
    have := pieceY_range hz
    omega)
  have l := homogeneous_residues (xs:=pieceL qs t k) (p:=k+t) (by
    intro z hz
    have := d.pieceL_range ok hz
    omega)
  rw [lx,sx] at x
  rw [ly] at y
  rw [ll] at l
  norm_cast at x y l
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · clear y l; omega
  · clear x l; omega
  · clear x y; omega
  · clear x l; omega
  · clear x l; omega
  · exact l.2.1
  · clear x y; omega

end Queen75.Full
