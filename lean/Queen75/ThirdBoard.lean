import Queen75.BoardReflection
import Queen75.FinalProfiles

/-!
# Part III. The 20 by 19 rectangle on the board

Vacancy indices here refer to 0,...,74. We centre the columns at
37+a and first shift the rows by 37+j, so the nineteen rows are odd.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI

def X (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs i) a
def T (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs (1-i)) a
def Y (qs : List Cell) (j : Nat) := coords (rows qs j) j
def R (qs : List Cell) (j : Nat) := coords (rows qs (1-j)) j
def H (qs : List Cell) (i j : Nat) (a : Int) := diff (groupAt qs i j) a j
def D (qs : List Cell) (i j : Nat) (a : Int) := diff (groupAt qs i (1-j)) a j
def S (qs : List Cell) (i j : Nat) (a : Int) := plus (groupAt qs i (1-j)) a j

structure Start (qs : List Cell) (i j : Nat) (a : Int) : Prop where
  ok : Legal 75 qs
  dom : Dominates 75 qs
  bal : Balanced19 qs
  ci : i ≤ 1
  rj : j ≤ 1
  x20 : vc qs i = 20
  tsize : vc qs (1-i) = 17 ∨ vc qs (1-i) = 18
  y19 : vr qs j = 19
  r18 : vr qs (1-j) = 18
  ax : Axis (columns qs i) (rows qs j) (groupAt qs i j) a
  centre : -18 ≤ a ∧ a ≤ 18

theorem start {qs : List Cell} {i j : Nat}
    (ok : Legal 75 qs) (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (ci : i ≤ 1) (rj : j ≤ 1) (x20 : vc qs i = 20)
    (tsize : vc qs (1-i) = 17 ∨ vc qs (1-i) = 18)
    (y19 : vr qs j = 19) (r18 : vr qs (1-j) = 18) :
    ∃ a, Start qs i j a := by
  obtain ⟨a,w,lo,hi⟩ := board_columns dom bal x20 (Nat.le_of_eq y19.symm)
  exact ⟨a,ok,dom,bal,ci,rj,x20,tsize,y19,r18,w,lo,hi⟩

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

variable {qs : List Cell} {i j : Nat} {a : Int}

def EvenType (qs : List Cell) (i j : Nat) (a : Int) : Prop :=
    ((i:Int)-(37+a))%2 = 0 ∧ (cellGroup qs i j).length = 9 ∧
    (cellGroup qs (1-i) (1-j)).length = 10 ∧
    (cellGroup qs i (1-j)).length = 9+j ∧ (cellGroup qs (1-i) j).length = 10-j ∧
    ((i=0 ∧ j=0) ∨ (i+j=1 ∧ vc qs (1-i)=18))

def OddType (qs : List Cell) (i j : Nat) (a : Int) : Prop :=
    ((i:Int)-(37+a))%2 = 1 ∧ i=1 ∧ j=1 ∧ a%2=1 ∧
    (cellGroup qs i j).length = 8 ∧ (cellGroup qs (1-i) (1-j)).length = 11 ∧
    (cellGroup qs i (1-j)).length = 9 ∧ (cellGroup qs (1-i) j).length = 10

/-- The two parity alternatives retain the four group sizes and the
restriction on the repeated column. The odd alternative forces both
selected parities to be the smaller board classes. -/
theorem Start.types (h : Start qs i j a) : EvenType qs i j a ∨ OddType qs i j a := by
  obtain ⟨u,v,w,t⟩ := occupancy_bounds qs
  obtain ⟨g₀,g₁⟩ := group_lengths qs
  obtain ⟨p,q,_⟩ := h.bal
  obtain ⟨e,f⟩ := sums qs
  have mean := h.ax.queenMean
  have ci := h.ci
  have rj := h.rj
  have x := h.x20
  have y := h.y19
  have z := h.tsize
  have r := h.r18
  unfold EvenType OddType
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    simp only [groupAt,Nat.reduceAdd,Nat.reduceMod,Nat.reduceSub] at mean x y z r ⊢ <;>
    simp <;> omega

theorem Start.total (h : Start qs i j a) :
    vc qs 0 + vc qs 1 + vr qs 0 + vr qs 1 ≤ 75 ∧ vr qs 0 + vr qs 1 = 37 := by
  have ci := h.ci
  have rj := h.rj
  have x := h.x20
  have y := h.y19
  have z := h.tsize
  have r := h.r18
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    simp only [Nat.reduceSub] at z r <;> omega

theorem Start.row_distinct (h : Start qs i j a) : (qs.map Prod.snd).Nodup := by
  apply distinct_of_vacancies
  · rw [List.length_map,← parity_lengths squareSum qs,h.bal.1,h.bal.2.1]
  · rw [← parity_lengths id]
    exact h.total.2

theorem Start.yl (h : Start qs i j a) : (Y qs j).length = 19 := by
  rw [Y,coords,List.length_map]; exact h.y19

theorem Start.rl (h : Start qs i j a) : (R qs j).length = 18 := by
  rw [R,coords,List.length_map]; exact h.r18

theorem Start.tl (h : Start qs i j a) :
    (T qs i a).length = 17 ∨ (T qs i a).length = 18 := by
  rw [T,coords,List.length_map]; exact h.tsize

theorem Start.hl (h : Start qs i j a) : (H qs i j a).length = 19 := by
  simp only [H,diff,Spacing.D,List.length_map,h.ax.num]

theorem Start.second (h : Start qs i j a) : (groupAt qs i (1-j)).length = 19 := by
  unfold groupAt Spacing.colour
  rcases (show (i+(1-j))%2=0 ∨ (i+(1-j))%2=1 by omega) with e|e
  · rw [e]; exact h.bal.1
  · rw [e]; exact h.bal.2.1

theorem Start.dl (h : Start qs i j a) : (D qs i j a).length = 19 := by
  simp only [D,diff,Spacing.D,List.length_map,h.second]

theorem Start.sl (h : Start qs i j a) : (S qs i j a).length = 19 := by
  simp only [S,plus,Spacing.S,List.length_map,h.second]

theorem Start.xb (h : Start qs i j a) (x : Int) (hx : x ∈ X qs i a) :
    -37 ≤ x ∧ x ≤ 37 ∧ x%2 = ((i:Int)-(37+a))%2 := by
  have := shifted_range hx
  have := shifted_range (h.ax.sym x hx)
  omega

theorem yp (y : Int) (hy : y ∈ Y qs j) : y%2=1 := by
  have := shifted_range hy
  omega

theorem Start.rp (h : Start qs i j a) (y : Int) (hy : y ∈ R qs j) : y%2=0 := by
  have := shifted_range hy
  have := h.rj
  omega

theorem Start.tp (h : Start qs i j a) (x : Int) (hx : x ∈ T qs i a) :
    x%2=1-((i:Int)-(37+a))%2 := by
  have := shifted_range hx
  have := h.ci
  omega

theorem hp (z : Int) (hz : z ∈ H qs i j a) : z%2=1-((i:Int)-(37+a))%2 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have : (q.1+q.2)%2=(i+j)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  simp only [Spacing.move,Spacing.shift] at e
  omega

theorem Start.dp (h : Start qs i j a) (z : Int) (hz : z ∈ D qs i j a) :
    z%2=((i:Int)-(37+a))%2 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have : (q.1+q.2)%2=(i+(1-j))%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  have := h.rj
  simp only [Spacing.move,Spacing.shift] at e
  omega

theorem Start.sp (h : Start qs i j a) (z : Int) (hz : z ∈ S qs i j a) :
    z%2=((i:Int)-(37+a))%2 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have : (q.1+q.2)%2=(i+(1-j))%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  have := h.rj
  simp only [Spacing.move,Spacing.shift] at e
  omega

theorem Start.tr (h : Start qs i j a) :
    Cover (T qs i a) (R qs j) (H qs i j a) (H qs i j a) := by
  have := h.ci
  have := h.rj
  have g : GridCovered (columns qs (1-i)) (rows qs (1-j)) (groupAt qs (1-i) (1-j)) :=
    subgrid_colour (vacancy_grid h.dom) (1-i) (1-j)
  rw [show groupAt qs (1-i) (1-j) = groupAt qs i j by
        unfold groupAt; rw [show (1-i+(1-j))%2=(i+j)%2 by omega]] at g
  have c : Cover (T qs i a) (R qs j) (H qs i j a) (plus (groupAt qs i j) a j) :=
    translate_grid g _ _
  intro x hx y hy
  exact (c x hx y hy).imp_right (fun e => (h.ax.labels j).symm.subset e)

theorem Start.xr (h : Start qs i j a) :
    Cover (X qs i a) (R qs j) (D qs i j a) (S qs i j a) :=
  translate_grid (subgrid_colour (vacancy_grid h.dom) i (1-j)) _ _

theorem Start.ty (h : Start qs i j a) :
    Cover (T qs i a) (Y qs j) (D qs i j a) (S qs i j a) := by
  have := h.ci
  have := h.rj
  have g : GridCovered (columns qs (1-i)) (rows qs j) (groupAt qs (1-i) j) :=
    subgrid_colour (vacancy_grid h.dom) (1-i) j
  rw [show groupAt qs (1-i) j = groupAt qs i (1-j) by
        unfold groupAt; rw [show (1-i+j)%2=(i+(1-j))%2 by omega]] at g
  exact translate_grid g _ _

end Queen75.Third
