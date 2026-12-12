import Queen75.Rect39Board
import Queen75.Occupancy

/-!
# Accounting and parity for the 39 by 37 grid

The second-colour column sum U has parity j, the index of the
larger row class. For opposite indices i,j, the twenty columns
must be even in centred coordinates. These two observations
exclude the possible exceptional radius 38 after reflection.
-/
namespace Queen75.Rect39
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
set_option maxHeartbeats 2000000

variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem totals (gs : List Cell) (a : Int) :
    (diff gs a 0).sum + (plus gs a 0).sum = 2*(Full.qY gs).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [diff,plus,Spacing.D,Spacing.S,Full.qY,Full.axis,Spacing.move,Spacing.shift,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem Board.row_account (b : Board qs i j a) :
    (Full.qY qs).sum + (Full.rows qs).sum = 0 ∧
    Even.sq (Full.qY qs) + Even.sq (Full.rows qs) = 35150 := by
  have l := b.row_parts.length_eq
  rw [List.length_append,b.grid.ly,b.grid.lr] at l
  rw [Full.rows,Full.axis,List.length_map] at l
  obtain ⟨r,_,_,lr,sr,er⟩ := Full.accounting (ts := qs.map Prod.snd) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (b.ok.2 _ hq).2)
  rw [List.length_map,b.len] at lr
  have el : r=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [el,List.sum_nil] at sr
  rw [el,show Even.sq [] = 0 by rfl,Int.add_zero] at er
  exact ⟨sr,er⟩

theorem Board.row_sum (b : Board qs i j a) :
    (Y qs j).sum + (R qs j).sum + (H qs i j a).sum + (J qs i j a).sum + U qs i j a = 0 := by
  have part : (Full.qY (groupAt qs i j) ++ Full.qY (groupAt qs i (1-j))).Perm
      (Full.qY qs) := by
    unfold Full.qY Full.axis
    rw [← List.map_append,← List.map_append]
    exact (b.colours.map _).map _
  have := (Full.perm_moments b.row_parts).1
  have := (Full.perm_moments part).1
  have := b.row_account.1
  have := totals (groupAt qs i j) a
  have := totals (groupAt qs i (1-j)) a
  have := Even.perm_sum (b.ax.labels 0)
  have := label_difference (groupAt qs i (1-j)) a
  unfold H J U
  omega

theorem label_parity {x : Int} (hx : x ∈ diff (groupAt qs i j) a 0) :
    x%2 = ((i:Int)+j+a)%2 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have hp : (q.1+q.2)%2=(i+j)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  simp only [Spacing.move,Spacing.shift] at e
  omega

theorem Board.u_parity (b : Board qs i j a) : U qs i j a % 2 = j := by
  have := b.rj
  have h := (Full.homogeneous_residues (p := (i:Int)+j+a) (xs := H qs i j a)
    (fun _ hx => label_parity hx)).1
  have k := (Full.homogeneous_residues (p := (i:Int)+(1-(j:Int))+a) (xs := J qs i j a)
    (by intro x hx; have := label_parity hx; omega)).1
  have y := (Full.homogeneous_residues (p := (j:Int)-37) (xs := Y qs j) (by
    intro z hz; have := shifted_range hz; omega)).1
  have r := (Full.homogeneous_residues (p := (j:Int)) (xs := R qs j) (by
    intro z hz; have := shifted_range hz; omega)).1
  rw [b.grid.lh] at h
  rw [b.grid.lj] at k
  rw [b.grid.ly] at y
  rw [b.grid.lr] at r
  simp only [show ((19:Nat):Int)=19 by rfl,show ((18:Nat):Int)=18 by rfl] at h k y r
  have := b.row_sum
  omega

private theorem sums (qs : List Cell) :
    Interp.U (Spacing.colour qs 0) % 2 = ((cellGroup qs 1 1).length : Int)%2 ∧
    Interp.U (Spacing.colour qs 1) % 2 = ((cellGroup qs 1 0).length : Int)%2 := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    have hx : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
    have hy : q.2 % 2 = 0 ∨ q.2 % 2 = 1 := by omega
    have hc : squareSum q % 2 = (q.1 % 2 + q.2 % 2) % 2 := Nat.add_mod _ _ _
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      simp [Interp.U,Spacing.colour,cellGroup,byParity,List.filter_cons,hc,hx,hy] at ih ⊢ <;>
      omega

theorem Board.opposite (b : Board qs i j a) (m : i ≠ j) :
    ((i:Int)-(37+a))%2 = 0 := by
  obtain ⟨u,v,w,t⟩ := occupancy_bounds qs
  obtain ⟨g₀,g₁⟩ := group_lengths qs
  obtain ⟨p,q,_⟩ := balanced38 b.ok b.dom b.len
  obtain ⟨e,f⟩ := sums qs
  have mean := b.ax.queenMean
  have ci := b.ci
  have rj := b.rj
  have x := b.x20
  have y := b.y19
  have z := b.t19
  have r := b.r18
  rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [groupAt,Nat.reduceAdd,Nat.reduceMod,Nat.reduceSub] at mean x y z r ⊢ <;>
    simp <;> omega

theorem Board.col_parts (b : Board qs i j a) :
    (columns qs i ++ columns qs (1-i)).Perm (vacant 75 (qs.map Prod.fst)) := by
  have := b.ci
  exact parts id _ (k:=i) (m:=1-i) b.ci (by omega) (by omega)

theorem Board.col_len (b : Board qs i j a) :
    (vacant 75 (qs.map Prod.fst)).length = 39 := by
  rw [← b.col_parts.length_eq,List.length_append]
  change vc qs i + vc qs (1-i) = 39
  rw [b.x20,b.t19]

private theorem sh (ts : List Nat) (a : Int) :
    (coords ts a).sum = (Full.axis ts).sum - (ts.length:Int)*a := by
  induction ts with
  | nil => simp [coords,Full.axis]
  | cons x xs ih =>
    simp only [Full.axis,coords,Spacing.shift,List.map_cons,List.sum_cons,List.length_cons,
      Int.ofNat_succ,Int.add_mul,Int.one_mul] at ih ⊢
    omega

private theorem two (r : List Int) (l : r.length = 2)
    (bd : ∀ x ∈ r, -37 ≤ x ∧ x ≤ 37) : -74 ≤ r.sum ∧ r.sum ≤ 74 := by
  match r with
  | [] => contradiction
  | [x] => simp at l
  | x::y::r =>
    have := bd x List.mem_cons_self
    have := bd y (List.mem_cons_of_mem x List.mem_cons_self)
    rw [List.length_cons,List.length_cons] at l
    rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.sum_cons,List.sum_cons,
      List.sum_nil]
    omega

theorem Board.column_sum (b : Board qs i j a) :
    -74 ≤ 77*a + (T qs i a).sum + U qs i j a ∧
    77*a + (T qs i a).sum + U qs i j a ≤ 74 := by
  have s : (X qs i a ++ T qs i a).Perm (coords (vacant 75 (qs.map Prod.fst)) a) := by
    unfold X T coords
    rw [← List.map_append]
    exact b.col_parts.map _
  have p : (coords ((groupAt qs i j).map Prod.fst) a ++
      coords ((groupAt qs i (1-j)).map Prod.fst) a).Perm (coords (qs.map Prod.fst) a) := by
    unfold coords
    rw [← List.map_append,← List.map_append]
    exact (b.colours.map _).map _
  obtain ⟨r,_,bd,lr,sr,_⟩ := Full.accounting (ts := qs.map Prod.fst) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (b.ok.2 _ hq).1)
  rw [b.col_len,List.length_map,b.len] at lr
  have := two _ (by omega) bd
  have c := (Full.perm_moments s).1
  have d := (Full.perm_moments p).1
  rw [b.grid.sx,sh,b.col_len,show ((39:Nat):Int)=39 by rfl] at c
  rw [sh (qs.map Prod.fst),List.length_map,b.len,show ((38:Nat):Int)=38 by rfl] at d
  have := label_difference (groupAt qs i j) a
  have := Even.perm_sum (b.ax.labels 0)
  unfold U
  omega

/-- One missing reflection and two repeated occurrences bound the
column centre within one unit of the board centre. -/
theorem Board.centre (b : Board qs i j a) (z : U qs i j a = 0) : -1 ≤ a ∧ a ≤ 1 := by
  obtain ⟨_,⟨t,ht,p⟩,_⟩ := b.grid.extend (zero_iff.mp z) (b.no_origin z)
  have s : (mirror (T qs i a)).sum = 0 := by
    simpa using Full.odd_sum (nd_distinct _) (mirror_symm (T qs i a)) id (fun _ => rfl)
  rw [Even.perm_sum p,List.sum_cons] at s
  have := shifted_range ht
  have := b.column_sum
  omega

theorem Board.t_bound (b : Board qs i j a) (z : U qs i j a = 0) :
    ∀ x ∈ mirror (T qs i a), -37 ≤ x ∧ x ≤ 37 := by
  have := b.centre z
  have := b.ci
  have j0 : j=0 := by have := b.u_parity; omega
  have edge : i=1 → a%2=0 := fun u => by
    have := b.opposite (by omega)
    omega
  have m : ∀ x ∈ T qs i a, -37 ≤ x ∧ x ≤ 37 := by
    intro x hx
    have := shifted_range hx
    omega
  intro x hx
  rcases mem_mirror.mp hx with h|h
  · exact m x h
  · have := m _ h; omega

end Queen75.Rect39
