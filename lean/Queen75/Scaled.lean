import Queen75.FullVariance
import Queen75.Complete

/-!
# The parity classes in a common centred coordinate system

All four parity grids use the same scale and the same origins. Appending
their column, row and label lists recovers the full rectangle up to
permutations, so the moment identities apply at both scales.
-/
namespace Queen75.Full

def X4 (qs : List Cell) (t i : Int) := centred (pieceX qs t i) 0
def Y4 (qs : List Cell) (v j : Int) := centred (pieceY qs j) v
def L4 (qs : List Cell) (t v k : Int) := centred (pieceL qs t k) v

structure Scaled (qs : List Cell) (t v : Int) : Prop where
  cov : ∀ i j, ZI.Cover (X4 qs t i) (Y4 qs v j)
    (L4 qs t v ((i+j)%2)) (L4 qs t v ((i+j)%2))
  nx : ∀ i, (X4 qs t i).Nodup
  ny : ∀ j, (Y4 qs v j).Nodup
  nl : ∀ k, (L4 qs t v k).Nodup
  lx : ∀ i, 0 ≤ i ∧ i ≤ 1 → (X4 qs t i).length = 20
  ly : ∀ j, 0 ≤ j ∧ j ≤ 1 → (Y4 qs v j).length = 19
  ll : ∀ k, 0 ≤ k ∧ k ≤ 1 → (L4 qs t v k).length = 19
  sx : ∀ i, (X4 qs t i).sum = 0
  cx : ∀ i, ZI.cube (X4 qs t i) = 0
  sy0 : (Y4 qs v 0).sum = 19 * ((pieceY qs 0).sum - (pieceY qs 1).sum)
  sy1 : (Y4 qs v 1).sum = -(19 * ((pieceY qs 0).sum - (pieceY qs 1).sum))
  sl0 : (L4 qs t v 0).sum = 19 * ((pieceL qs t 0).sum - (pieceL qs t 1).sum)
  sl1 : (L4 qs t v 1).sum = -(19 * ((pieceL qs t 0).sum - (pieceL qs t 1).sum))
  all_cov : ZI.Cover (X4 qs t 0 ++ X4 qs t 1) (Y4 qs v 0 ++ Y4 qs v 1)
    (L4 qs t v 0 ++ L4 qs t v 1) (L4 qs t v 0 ++ L4 qs t v 1)
  all_nx : (X4 qs t 0 ++ X4 qs t 1).Nodup
  all_ny : (Y4 qs v 0 ++ Y4 qs v 1).Nodup
  all_nl : (L4 qs t v 0 ++ L4 qs t v 1).Nodup

private theorem split_scaled (xs : List Int) :
    (xs.filter (fun x => x%2 == 0) ++ xs.filter (fun x => x%2 == 1)).Perm xs := by
  have e : (fun x : Int => !(x%2 == 0)) = (fun x : Int => x%2 == 1) := by
    funext x
    rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;> simp [hx]
  have p := List.filter_append_perm (fun x => x%2 == 0) xs
  rw [e] at p
  exact p

private theorem append_x (qs : List Cell) (t : Int) :
    (X4 qs t 0 ++ X4 qs t 1).Perm (centred (cols qs) (19*(2*t))) := by
  rw [X4, X4, centred, centred, ← List.map_append, pieceX, pieceX,
    ← List.map_append, List.map_map, centred]
  simp only [Function.comp_def, show (fun x : Int => 38*(x-t)-0) =
    (fun x => 38*x-19*(2*t)) by funext x; omega]
  exact (split_scaled _).map _

private theorem append_y (qs : List Cell) (v : Int) :
    (Y4 qs v 0 ++ Y4 qs v 1).Perm (centred (rows qs) v) := by
  rw [Y4, Y4, centred, centred, ← List.map_append]
  exact (split_scaled _).map _

private theorem append_l (qs : List Cell) (t v : Int) :
    (L4 qs t v 0 ++ L4 qs t v 1).Perm (centred (diff qs) (v-19*(2*t))) := by
  rw [L4, L4, centred, centred, ← List.map_append, pieceL, pieceL,
    ← List.map_append, List.map_map, centred]
  simp only [Function.comp_def, show (fun x : Int => 38*(x+t)-v) =
    (fun x => 38*x-(v-19*(2*t))) by funext x; omega]
  exact (split_scaled _).map _

/-- An odd integrand has zero sum over a symmetric list of distinct nodes. -/
theorem odd_sum {xs : List Int} (nx : xs.Nodup) (sym : Imbalance.Symmetric xs)
    (f : Int → Int) (odd : ∀ x, f (-x) = -f x) : (xs.map f).sum = 0 := by
  have sub : xs ⊆ xs.map Neg.neg :=
    fun x hx => List.mem_map.mpr ⟨-x,sym x hx,Int.neg_neg x⟩
  obtain ⟨w,hp⟩ := Even.extraction _ _ nx sub
  have len := hp.length_eq
  rw [List.length_map,List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil] at hp
  have neg (a : List Int) : ((a.map Neg.neg).map f).sum = -(a.map f).sum := by
    induction a with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,odd,ih,List.map_cons,List.sum_cons]
      omega
  have eq := Even.perm_sum (hp.map f)
  rw [neg] at eq
  omega

theorem first_pair (xs ys : List Int) (v : Int)
    (lx : (centred xs v).length = 19) (ly : (centred ys v).length = 19)
    (s : xs.sum + ys.sum = v) :
    (centred xs v).sum = 19*(xs.sum-ys.sum) ∧
    (centred ys v).sum = -(19*(xs.sum-ys.sum)) := by
  simp only [centred,List.length_map] at lx ly
  rw [centred_sum, centred_sum, lx, ly]
  omega

theorem Data.scaled {qs : List Cell} {r : List Int} {t v : Int}
    (d : Data qs r (2*t) v) (dom : Dominates 75 qs) (b : Balanced19 qs)
    (r0 : vr qs 0 = 19) (r1 : vr qs 1 = 19) : Scaled qs t v := by
  have pieces := d.pieces dom b r0 r1
  have ly : ∀ j, 0 ≤ j ∧ j ≤ 1 → (Y4 qs v j).length = 19 := by
    intro j hj
    obtain ⟨_,_,_,_,_,l,_⟩ := pieces 0 j (by decide) hj
    simp [Y4, centred, l]
  have ll : ∀ k, 0 ≤ k ∧ k ≤ 1 → (L4 qs t v k).length = 19 := by
    intro k hk
    obtain ⟨_,_,_,_,_,_,l,_⟩ := pieces 0 k (by decide) hk
    rw [show (0+k)%2 = k by omega] at l
    simp [L4, centred, l]
  obtain ⟨sy,sl,_⟩ := d.accounting
  obtain ⟨sy0,sy1⟩ := first_pair _ _ v (ly 0 (by decide)) (ly 1 (by decide)) sy
  obtain ⟨sl0,sl1⟩ := first_pair _ _ v (ll 0 (by decide)) (ll 1 (by decide)) sl
  have nx (i : Int) : (X4 qs t i).Nodup := centred_nd (pieceX_nd _ _ _) _
  have sym (i : Int) : Imbalance.Symmetric (X4 qs t i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨-y,d.piece_symmetry i y hy,by omega⟩
  refine ⟨?_,nx,fun _ => centred_nd (pieceY_nd _ _) _,
    fun _ => centred_nd (d.pieceL_nd _) _,?_,ly,ll,?_,?_,sy0,sy1,sl0,sl1,?_,
    (append_x _ _).symm.nodup (centred_nd (cols_nd qs) _),
    (append_y _ _).symm.nodup (centred_nd (rows_nd qs) _),
    (append_l _ _ _).symm.nodup d.symmetry.2.2.1⟩
  · intro i j x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    rcases d.piece_cover i j a ha c hc with hd|hs
    · exact .inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,hs,by omega⟩)
  · intro i hi
    obtain ⟨_,_,_,_,l,_⟩ := pieces i 0 hi (by decide)
    simp [X4, centred, l]
  · intro i
    simpa only [List.map_id_fun, id_eq] using odd_sum (nx i) (sym i) id (fun _ => rfl)
  · intro i
    exact odd_sum (nx i) (sym i) (fun x => x^3)
      (by intro x; simp [Int.pow_succ,Int.pow_zero,Int.mul_neg,Int.neg_mul])
  · intro x hx y hy
    have sub := (append_l qs t v).symm.subset
    exact (d.common_cover x ((append_x qs t).subset hx) y ((append_y qs v).subset hy)).imp
      (fun h => sub h) (fun h => sub h)

end Queen75.Full
