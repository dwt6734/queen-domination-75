import Queen75.Rect39Orient

/-!
# Excluding the full 39 by 37 vacancy profile

All calculations in this file use the actual occupied coordinates
and the two extra column occurrences, counted with multiplicity.
The target is the unrestricted board statement ExcludePattern.
-/
namespace Queen75.Rect39
open Queen75.BoardReflection
open Queen75.Even (sq)
set_option maxHeartbeats 3000000

private theorem translate (l : List Nat) (t : Int) :
    coords l t = sub (Full.axis l) t := by
  simp only [coords,Full.axis,sub,List.map_map,Function.comp_def,Spacing.shift]
  exact List.map_congr_left (by intro x _; unfold Spacing.shift; omega)

private theorem sub_sq (l : List Int) (t : Int) :
    sq (sub l t) = sq l - 2*(t*l.sum) + (l.length:Int)*(t*t) := by
  have h := (Full.sq_translation l (-t)).2
  simpa only [sub,Int.sub_eq_add_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg] using h

private theorem two (r : List Int) (l : r.length=2) : ∃ p q, r=[p,q] := by
  cases r with
  | nil => contradiction
  | cons p r =>
    rw [List.length_cons] at l
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp (show r.length=1 by omega)
    exact ⟨p,q,rfl⟩

variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem Board.columns_exact (b : Board qs i j a) :
    ∃ p q : Int, (-37 ≤ p ∧ p ≤ 37) ∧ (-37 ≤ q ∧ q ≤ 37) ∧
      p+q = 77*a + (T qs i a).sum + U qs i j a ∧
      sq (X qs i a) + sq (T qs i a) + sq (sub (Full.qX qs) a) =
        35150 + 75*(a*a) + (p-a)*(p-a) + (q-a)*(q-a) := by
  have s : (X qs i a ++ T qs i a).Perm (sub (Full.cols qs) a) := by
    unfold Full.cols
    rw [← translate]
    unfold X T coords
    rw [← List.map_append]
    exact b.col_parts.map _
  have p : (coords ((groupAt qs i j).map Prod.fst) a ++
      coords ((groupAt qs i (1-j)).map Prod.fst) a).Perm (sub (Full.qX qs) a) := by
    unfold Full.qX
    rw [← translate]
    unfold coords
    rw [← List.map_append,← List.map_append]
    exact (b.colours.map _).map _
  obtain ⟨r,_,bd,lr,sr,er⟩ := Full.accounting (ts := qs.map Prod.fst) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (b.ok.2 _ hq).1)
  rw [b.col_len,List.length_map,b.len] at lr
  obtain ⟨x,y,rfl⟩ := two r (by omega)
  have cols : (Full.cols qs).length=39 := by
    rw [Full.cols,Full.axis,List.length_map,b.col_len]
  have queens : (Full.qX qs).length=38 := by simp [Full.qX,Full.axis,b.len]
  have se : (Full.qX qs).sum + (Full.cols qs).sum = x+y := by
    simpa only [List.sum_cons,List.sum_nil,Int.add_zero] using sr
  have ee : sq (Full.qX qs) + sq (Full.cols qs) = 35150+(x*x+y*y) := by
    simpa only [sq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] using er
  refine ⟨x,y,bd x (by simp),bd y (by simp),?_,?_⟩
  · have c := (Full.perm_moments s).1
    have d := (Full.perm_moments p).1
    rw [b.grid.sx,sub_sum,cols,show ((39:Nat):Int)=39 by rfl] at c
    rw [sub_sum,queens,show ((38:Nat):Int)=38 by rfl] at d
    have := label_difference (groupAt qs i j) a
    have := Even.perm_sum (b.ax.labels 0)
    unfold U
    omega
  · rw [(Full.perm_moments s).2,sub_sq,sub_sq,cols,queens,
      show ((39:Nat):Int)=39 by rfl,show ((38:Nat):Int)=38 by rfl]
    calc
      _ = (sq (Full.qX qs) + sq (Full.cols qs)) -
          2*(a*((Full.qX qs).sum + (Full.cols qs).sum)) + 77*(a*a) := by int_ring
      _ = _ := by rw [se,ee]; int_ring

private theorem Board.rows_exact (b : Board qs i j a) (t : Int) :
    sq (sub (Y qs j) t) + sq (sub (R qs j) t) + sq (sub (Full.qY qs) t) =
      35150 + 75*(t*t) := by
  have r : (sub (Y qs j) t ++ sub (R qs j) t).Perm (sub (Full.rows qs) t) := by
    unfold sub
    rw [← List.map_append]
    exact b.row_parts.map _
  have l : (Full.rows qs).length=37 := by
    rw [← b.row_parts.length_eq,List.length_append,b.grid.ly,b.grid.lr]
  have n : (Full.qY qs).length=38 := by simp [Full.qY,Full.axis,b.len]
  rw [(Full.perm_moments r).2,sub_sq,sub_sq,l,n,show ((37:Nat):Int)=37 by rfl,
    show ((38:Nat):Int)=38 by rfl]
  calc
    _ = (sq (Full.qY qs) + sq (Full.rows qs)) -
        2*(t*((Full.qY qs).sum + (Full.rows qs).sum)) + 75*(t*t) := by int_ring
    _ = _ := by rw [b.row_account.1,b.row_account.2]; simp

private theorem diagonal (l : List Cell) (a t : Int) :
    sq (sub (diff l a 0) t) + sq (sub (plus l a 0) t) =
      2*(sq (sub (Full.qX l) a) + sq (sub (Full.qY l) t)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have norm (x y : Int) :
        ((y-(37+0))-(x-(37+a))-t)*((y-(37+0))-(x-(37+a))-t) +
        ((y-(37+0))+(x-(37+a))-t)*((y-(37+0))+(x-(37+a))-t) =
        2*((x-37-a)*(x-37-a)+(y-37-t)*(y-37-t)) := by int_ring
    simp only [sq,sub,Full.qX,Full.qY,Full.axis,diff,plus,Spacing.D,Spacing.S,
      List.map_cons,List.sum_cons,Spacing.move,Spacing.shift] at ih ⊢
    have := norm p.1 p.2
    omega

private theorem Board.labels_exact (b : Board qs i j a) (t : Int) :
    2*sq (sub (H qs i j a) t) + sq (sub (J qs i j a) t) + sq (sub (K qs i j a) t) =
      2*(sq (sub (Full.qX qs) a) + sq (sub (Full.qY qs) t)) := by
  have px : (sub (Full.qX (groupAt qs i j)) a ++
      sub (Full.qX (groupAt qs i (1-j))) a).Perm (sub (Full.qX qs) a) := by
    unfold Full.qX Full.axis sub
    rw [← List.map_append,← List.map_append,← List.map_append]
    exact ((b.colours.map _).map _).map _
  have py : (sub (Full.qY (groupAt qs i j)) t ++
      sub (Full.qY (groupAt qs i (1-j))) t).Perm (sub (Full.qY qs) t) := by
    unfold Full.qY Full.axis sub
    rw [← List.map_append,← List.map_append,← List.map_append]
    exact ((b.colours.map _).map _).map _
  have first : sq (sub (diff (groupAt qs i j) a 0) t) =
      sq (sub (plus (groupAt qs i j) a 0) t) :=
    Even.perm_sum (((b.ax.labels 0).map (·-t)).map (fun x => x*x))
  have := diagonal (groupAt qs i j) a t
  have := diagonal (groupAt qs i (1-j)) a t
  rw [← (Full.perm_moments px).2,← (Full.perm_moments py).2]
  unfold H J K
  omega

/-- The complete 39 by 37 case, for fixed parity indices and centre. -/
theorem Board.impossible (b : Board qs i j a) : False := by
  obtain ⟨t,r0,h0,ne,alt⟩ := b.aligned
  obtain ⟨p,q,hp,hq,sum,ex⟩ := b.columns_exact
  have ey := b.rows_exact t
  have el := b.labels_exact t
  have g := b.grid
  have rs := b.row_sum
  have gap := g.discrepancy
  have df : (K qs i j a).sum-(J qs i j a).sum = 2*U qs i j a := label_difference _ _
  apply (g.shifted t).aligned_impossible (a:=a) (t:=t) (p:=p) (q:=q)
    b.bound _ hp hq sum b.nonzero
  all_goals
    try simp only [sub_sum,g.ly,g.lr,g.lh,g.lj,g.lk,show ((19:Nat):Int)=19 by rfl,
      show ((18:Nat):Int)=18 by rfl]
    omega

/-- No legal list of 38 queens with the specified vacancy profile
dominates the board. No restrictions on the queen locations or
the repeated column occurrences are imposed. -/
theorem exclude : ExcludePattern ((20,19),(19,18)) := by
  intro qs ok len prof dom
  obtain ⟨_,_,_,b⟩ := board ok len prof dom
  exact b.impossible

end Queen75.Rect39
