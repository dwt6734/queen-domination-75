import Queen75.Rect39Energy
import Queen75.NineCases

/-!
# Passage from the board to the four grids

Here only the columns are centred at the mean of their larger class.
The rows use the fixed board centre. The energy lower bound counts
each of the 75 rows once by joining the occupied and vacant rows.
-/
namespace Queen75.Rect39
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
set_option maxHeartbeats 2000000

def X (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs i) a
def T (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs (1-i)) a
def Y (qs : List Cell) (j : Nat) := coords (rows qs j) 0
def R (qs : List Cell) (j : Nat) := coords (rows qs (1-j)) 0
def H (qs : List Cell) (i j : Nat) (a : Int) := diff (groupAt qs i j) a 0
def J (qs : List Cell) (i j : Nat) (a : Int) := diff (groupAt qs i (1-j)) a 0
def K (qs : List Cell) (i j : Nat) (a : Int) := plus (groupAt qs i (1-j)) a 0
def U (qs : List Cell) (i j : Nat) (a : Int) :=
  (coords ((groupAt qs i (1-j)).map Prod.fst) a).sum

structure Board (qs : List Cell) (i j : Nat) (a : Int) : Prop where
  ok : Legal 75 qs
  len : qs.length = 38
  dom : Dominates 75 qs
  ci : i ≤ 1
  rj : j ≤ 1
  x20 : vc qs i = 20
  t19 : vc qs (1-i) = 19
  y19 : vr qs j = 19
  r18 : vr qs (1-j) = 18
  ax : Axis (columns qs i) (rows qs j) (groupAt qs i j) a
  bound : -18 ≤ a ∧ a ≤ 18

variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem sizes_split {x y m n : Nat} (h : sizes x y = (m,n)) :
    (x=m ∧ y=n) ∨ (y=m ∧ x=n) := by
  simp only [sizes,Prod.mk.injEq] at h
  omega

theorem board (ok : Legal 75 qs) (len : qs.length = 38)
    (prof : profile qs = ((20,19),(19,18))) (dom : Dominates 75 qs) :
    ∃ i j a, Board qs i j a := by
  obtain ⟨x,y⟩ := Prod.mk.inj prof
  have cx : ∃ i, i≤1 ∧ vc qs i=20 ∧ vc qs (1-i)=19 := by
    rcases sizes_split x with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  have cy : ∃ j, j≤1 ∧ vr qs j=19 ∧ vr qs (1-j)=18 := by
    rcases sizes_split y with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  obtain ⟨i,ci,hx,ht⟩ := cx
  obtain ⟨j,rj,hy,hr⟩ := cy
  obtain ⟨a,ax,bd⟩ := board_columns dom (balanced38 ok dom len) hx (Nat.le_of_eq hy.symm)
  exact ⟨i,j,a,ok,len,dom,ci,rj,hx,ht,hy,hr,ax,bd⟩

theorem Board.grid (b : Board qs i j a) :
    Grid (X qs i a) (T qs i a) (Y qs j) (R qs j)
      (H qs i j a) (J qs i j a) (K qs i j a) := by
  have := b.ci
  have := b.rj
  have other : (groupAt qs i (1-j)).length = 19 := by
    have bal := balanced38 b.ok b.dom b.len
    unfold groupAt Spacing.colour
    rcases (show (i+(1-j))%2=0 ∨ (i+(1-j))%2=1 by omega) with e|e
    · rw [e]; exact bal.1
    · rw [e]; exact bal.2.1
  refine ⟨b.ax.nd,shifted_nd _ _ _,shifted_nd _ _ _,shifted_nd _ _ _,b.ax.ndD 0,
    b.ax.size,?_,?_,?_,?_,?_,?_,b.ax.sym,b.ax.sum,b.ax.cover 0,?_,?_,?_,?_,?_,?_⟩
  · rw [T,coords,List.length_map]; exact b.t19
  · rw [Y,coords,List.length_map]; exact b.y19
  · rw [R,coords,List.length_map]; exact b.r18
  · simp only [H,diff,Spacing.D,List.length_map,b.ax.num]
  · simp only [J,diff,Spacing.D,List.length_map,other]
  · simp only [K,plus,Spacing.S,List.length_map,other]
  · have g : GridCovered (columns qs (1-i)) (rows qs (1-j)) (groupAt qs (1-i) (1-j)) :=
      subgrid_colour (vacancy_grid b.dom) (1-i) (1-j)
    rw [show groupAt qs (1-i) (1-j) = groupAt qs i j by
      unfold groupAt; rw [show (1-i+(1-j))%2=(i+j)%2 by omega]] at g
    intro x hx y hy
    exact (translate_grid g (37+a) (37+0) x hx y hy).imp id (fun m => (b.ax.labels 0).symm.subset m)
  · exact translate_grid (subgrid_colour (vacancy_grid b.dom) i (1-j)) _ _
  · have g : GridCovered (columns qs (1-i)) (rows qs j) (groupAt qs (1-i) j) :=
      subgrid_colour (vacancy_grid b.dom) (1-i) j
    rw [show groupAt qs (1-i) j = groupAt qs i (1-j) by
      unfold groupAt; rw [show (1-i+j)%2=(i+(1-j))%2 by omega]] at g
    exact translate_grid g _ _
  · refine ⟨((i:Int)-(37+a))%2,?_,?_⟩ <;> intro x hx <;> have := shifted_range hx <;> omega
  · refine ⟨((j:Int)-37)%2,?_,?_⟩ <;> intro y hy <;> have := shifted_range hy <;> omega
  · intro x hx
    have := shifted_range hx
    have := shifted_range (b.ax.sym _ hx)
    omega

theorem label_difference (gs : List Cell) (a : Int) :
    (plus gs a 0).sum - (diff gs a 0).sum = 2*(coords (gs.map Prod.fst) a).sum := by
  induction gs with
  | nil => rfl
  | cons q gs ih =>
    simp only [plus,diff,Spacing.D,Spacing.S,coords,List.map_cons,List.sum_cons,
      Spacing.move] at ih ⊢
    omega

theorem zero_iff : U qs i j a = 0 ↔ (J qs i j a).sum = (K qs i j a).sum := by
  unfold J K U
  have := label_difference (groupAt qs i (1-j)) a
  omega

theorem parts {α : Type} (f : α → Nat) (l : List α) {k m : Nat}
    (p : k≤1) (q : m≤1) (h : k≠m) : (byParity f l k ++ byParity f l m).Perm l := by
  have e : (fun x => !(f x%2 == k)) = (fun x => f x%2 == m) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    omega
  have a := List.filter_append_perm (fun x => f x%2 == k) l
  rw [e] at a
  exact a

theorem Board.colours (b : Board qs i j a) :
    (groupAt qs i j ++ groupAt qs i (1-j)).Perm qs := by
  have := b.rj
  exact parts squareSum qs (k := (i+j)%2) (m := (i+(1-j))%2)
    (by omega) (by omega) (by omega)

theorem Board.row_parts (b : Board qs i j a) :
    (Y qs j ++ R qs j).Perm (Full.rows qs) := by
  have := b.rj
  have p := parts id (vacant 75 (qs.map Prod.snd)) (k:=j) (m:=1-j)
    b.rj (by omega) (by omega)
  have e := p.map (Spacing.shift (37+0))
  rw [List.map_append] at e
  exact e

private theorem full_rows (b : Board qs i j a) (s : Int) :
    12689150 ≤ mass s (Full.qY qs) + mass s (Full.rows qs) := by
  have l := b.row_parts.length_eq
  rw [List.length_append,b.grid.ly,b.grid.lr] at l
  have n : (vacant 75 (qs.map Prod.snd)).length = 37 := by
    rw [Full.rows,Full.axis,List.length_map] at l
    omega
  obtain ⟨r,_,_,lr,sr,er⟩ := Full.accounting (ts := qs.map Prod.snd) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (b.ok.2 _ hq).2)
  rw [n,List.length_map,b.len] at lr
  have el : r=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [el,List.sum_nil] at sr
  rw [el,show Even.sq [] = 0 by rfl,Int.add_zero] at er
  change (Full.qY qs).sum + (Full.rows qs).sum = 0 at sr
  change Even.sq (Full.qY qs) + Even.sq (Full.rows qs) = 35150 at er
  have lq : (Full.qY qs).length = 38 := by simp [Full.qY,Full.axis,b.len]
  rw [mass_eq,mass_eq,lq,←l,show ((38:Nat):Int)=38 by rfl,show ((19+18:Nat):Int)=37 by rfl]
  have ns := nonneg s
  have zz := congrArg (fun t : Int => 38*s*t) sr
  simp only [Int.mul_add,Int.mul_zero] at zz
  omega

private theorem queen_rows (gs : List Cell) (a s : Int) :
    2 * mass s (Full.qY gs) ≤ mass s (diff gs a 0) + mass s (plus gs a 0) := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons q gs ih =>
    have diff_sq (x y : Int) :
        (19*(y-x)-s)*(19*(y-x)-s) + (19*(y+x)-s)*(19*(y+x)-s) =
          2*((19*y-s)*(19*y-s)) + 722*(x*x) := by int_ring
    simp only [mass,Full.qY,Full.axis,diff,plus,Spacing.D,Spacing.S,List.map_cons,
      List.sum_cons,Spacing.move,Spacing.shift,Int.add_zero] at ih ⊢
    have := diff_sq ((q.1:Int)-(37+a)) ((q.2:Int)-37)
    have := nonneg ((q.1:Int)-(37+a))
    omega

/-- The branch U=0, 0∈T is impossible on the board. -/
theorem Board.no_origin (b : Board qs i j a) (z : U qs i j a=0) : 0 ∉ T qs i a := by
  intro vac
  have zero := zero_iff.mp z
  obtain ⟨p,q,_⟩ := b.grid.origin zero vac
  let s := (Y qs j).sum
  have rows := full_rows b s
  rw [← mass_perm s b.row_parts,mass_append] at rows
  have f := queen_rows (groupAt qs i j) a s
  rw [← mass_perm s (b.ax.labels 0)] at f
  have k := queen_rows (groupAt qs i (1-j)) a s
  have jk : (J qs i j a).Perm (K qs i j a) := p.trans q.symm
  change 2*mass s _ ≤ mass s (J qs i j a) + mass s (K qs i j a) at k
  rw [← mass_perm s jk] at k
  have part : (Full.qY (groupAt qs i j) ++ Full.qY (groupAt qs i (1-j))).Perm
      (Full.qY qs) := by
    unfold Full.qY Full.axis
    rw [← List.map_append,← List.map_append]
    exact (b.colours.map _).map _
  rw [← mass_perm s part,mass_append] at rows
  change 2*mass s _ ≤ mass s (H qs i j a) + mass s (H qs i j a) at f
  have upper := b.grid.energy zero vac
  unfold s at rows f k
  omega

end Queen75.Rect39
