import Queen75.FortyShort
import Queen75.FortyReflection

/-!
# Forty columns, thirty-seven rows and an odd twice-mean

The 19-row class uses a common set of 19 labels H. On the 18-row
class the roles of the colours are reversed, so the same H covers
both classes of columns recentered at each other's means. Their
union has at least 21 columns because the new means are distinct.
-/
namespace Queen75.Forty
open Queen75.BoardReflection Queen75.Spacing Queen75.Imbalance

variable {qs : List Cell} {j : Nat} {a b : Int}

private theorem shifted_nd {xs : List Nat} (n : xs.Nodup) (a : Int) :
    (coords xs a).Nodup := by
  rw [coords,List.Nodup,List.pairwise_map]
  exact n.imp (by intro x y h; unfold shift; omega)

private theorem difference (xs : List Nat) (a b : Int) :
    (coords xs b).sum = (coords xs a).sum + (xs.length:Int)*(a-b) := by
  induction xs with
  | nil => simp [coords]
  | cons x xs ih =>
    simp only [coords,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,shift] at ih ⊢
    omega

private def wide (qs : List Cell) (a b : Int) :=
  distinct (coords (columns qs 0) b ++ coords (columns qs 1) a)

private theorem enough (h : Pair qs j a b) (od : (a+b)%2=1) :
    21 ≤ (wide qs a b).length := by
  by_cases good : 21 ≤ (wide qs a b).length
  · exact good
  have same (xs : List Int) (n : xs.Nodup) (s : xs ⊆ wide qs a b) (l : xs.length=20) :
      (wide qs a b).sum = xs.sum := by
    obtain ⟨r,p⟩ := Even.extraction _ _ n s
    have len := p.length_eq
    rw [List.length_append,l] at len
    rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at p
    exact Even.perm_sum p
  have l0 : (columns qs 0).length=20 := h.col0
  have l1 : (columns qs 1).length=20 := h.col1
  have x := same (coords (columns qs 0) b) (shifted_nd (line_nd _ _) _)
    (fun _ hz => mem_distinct.mpr (List.mem_append_left _ hz)) (by simp [coords,l0])
  have y := same (coords (columns qs 1) a) (shifted_nd (line_nd _ _) _)
    (fun _ hz => mem_distinct.mpr (List.mem_append_right _ hz)) (by simp [coords,l1])
  rw [difference _ a b,h.left.sum,l0] at x
  rw [difference _ b a,h.right.sum,l1] at y
  omega

private theorem cover (h : Pair qs 1 a b) (od : (a+b)%2=1) :
    ZI.Cover (wide qs a b) (coords (rows qs 0) 0)
      (diff (groupAt qs 0 1) a 0) (diff (groupAt qs 0 1) a 0) := by
  have c0 : ZI.Cover (coords (columns qs 0) b) (coords (rows qs 0) 0)
      (diff (groupAt qs 1 1) b 0) (plus (groupAt qs 1 1) b 0) :=
    translate_grid (subgrid_colour (vacancy_grid h.dom) 0 0) _ _
  have c1 : ZI.Cover (coords (columns qs 1) a) (coords (rows qs 0) 0)
      (diff (groupAt qs 0 1) a 0) (plus (groupAt qs 0 1) a 0) :=
    translate_grid (subgrid_colour (vacancy_grid h.dom) 1 0) _ _
  intro x hx y hy
  rcases List.mem_append.mp (mem_distinct.mp hx) with m|m
  · have eq := (h.odd od).2.symm
    exact (c0 x m y hy).imp (fun p => eq.subset p)
      (fun p => eq.subset ((h.right.labels 0).symm.subset p))
  · exact (c1 x m y hy).imp id (fun p => (h.left.labels 0).symm.subset p)

private theorem sum_join (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

private theorem rows_of_labels (gs : List Cell) (a : Int) :
    (diff gs a 0).sum + (plus gs a 0).sum = 2*(Full.qY gs).sum := by
  induction gs with
  | nil => simp [diff,plus,D,S,Full.qY,Full.axis]
  | cons g gs ih =>
    simp only [diff,plus,D,S,Full.qY,Full.axis,move,shift,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem split {α : Type} (f : α → Nat) (ts : List α) :
    (byParity f ts 1 ++ byParity f ts 0).Perm ts := by
  have eq : (fun x => !(f x % 2 == 1)) = (fun x => f x % 2 == 0) := by
    funext x
    rcases (show f x%2=0 ∨ f x%2=1 by omega) with p|p <;> simp [p]
  have p := List.filter_append_perm (fun x => f x%2 == 1) ts
  rw [eq] at p
  exact p

private theorem rows_sum (qs : List Cell) :
    (coords (rows qs 1) 0).sum + (coords (rows qs 0) 0).sum = (Full.rows qs).sum := by
  rw [← sum_join]
  have p := (split id (vacant 75 (qs.map Prod.snd))).map (shift (37+0))
  rw [List.map_append] at p
  exact Even.perm_sum p

private theorem queens_sum (qs : List Cell) :
    (Full.qY (groupAt qs 0 1)).sum + (Full.qY (groupAt qs 1 1)).sum = (Full.qY qs).sum := by
  rw [← sum_join]
  have p := ((split squareSum qs).map Prod.snd).map (shift (37+0))
  rw [List.map_append,List.map_append] at p
  exact Even.perm_sum p

private theorem totals (h : Pair qs 1 a b) (ok : Legal 75 qs) (od : (a+b)%2=1) :
    (coords (rows qs 1) 0).sum + (coords (rows qs 0) 0).sum +
      2*(diff (groupAt qs 0 1) a 0).sum = 0 := by
  have := (h.row_sums ok).1
  have := rows_sum qs
  have := queens_sum qs
  have := rows_of_labels (groupAt qs 0 1) a
  have := rows_of_labels (groupAt qs 1 1) b
  have := Even.perm_sum (h.left.labels 0)
  have := Even.perm_sum (h.right.labels 0)
  have := Even.perm_sum (h.odd od).2
  omega

theorem Pair.odd_reduce (h : Pair qs j a b) (ok : Legal 75 qs) (od : (a+b)%2=1) :
    ∃ Z R T H U : List Int,
      Z.Nodup ∧ R.Nodup ∧ T.Nodup ∧ H.Nodup ∧ U.Nodup ∧
      Z.length=20 ∧ R.length=19 ∧ T.length=18 ∧ H.length=19 ∧ 21 ≤ U.length ∧
      ZI.Cover Z R H H ∧ ZI.Cover U T H H ∧ (∀ x ∈ R, -37 ≤ x ∧ x ≤ 37) ∧
      R.sum + T.sum + 2*H.sum = 0 := by
  have j1 : j = 1 := by have := h.parity ok; omega
  subst j
  refine ⟨coords (columns qs 0) a,coords (rows qs 1) 0,coords (rows qs 0) 0,
    diff (groupAt qs 0 1) a 0,wide qs a b,h.left.nd,
    shifted_nd (line_nd _ _) _,shifted_nd (line_nd _ _) _,h.left.ndD _,nd_distinct _,
    h.left.size,?_,?_,?_,enough h od,h.left.cover 0,cover h od,?_,totals h ok od⟩
  · rw [coords,List.length_map]
    exact h.row
  · rw [coords,List.length_map]
    exact h.other
  · simp [diff,D,h.left.num]
  · intro x hx
    have := shifted_range hx
    omega

/-- The full reflection preserves the column classes. -/
theorem Pair.integral (h : Pair qs j a b) (ok : Legal 75 qs) : a=b := by
  by_cases ev : (a+b)%2=0
  · exact h.even ev
  obtain ⟨Z,R,T,H,U,nz,nr,nt,nh,nu,lz,lr,lt,lh,lu,cz,cu,bound,acc⟩ :=
    h.odd_reduce ok (by omega)
  exact False.elim (short_exclusion nz nr nt nh nu lz lr lt lh lu cz cu bound acc)

end Queen75.Forty
