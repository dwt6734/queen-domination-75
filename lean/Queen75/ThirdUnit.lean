import Queen75.ThirdRows

/-!
# Part III. Ruling out step three on the regular odd branch

Each of four residue products is 10 by 9. Their joint requirement
of 72 labels, counting incidences, contradicts the concentration
bound for the second colour after the same vertical translation.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI Queen75.BoardReflection
open Queen75.Spacing (nr res)

private theorem total (l : List Int) : nr 0 l + nr 1 l + nr 2 l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with p|p|p <;>
      simp [nr,res,List.filter_cons,p] at ih ⊢ <;> omega

private theorem cost {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (i j d s : Int) (di : (j-i)%3=d) (si : (j+i)%3=s)
    (lx : nr i xs=10) (ly : nr j ys=9) : 18 ≤ nr d ds + nr s ss := by
  have a : (res i xs).Nodup := nx.sublist List.filter_sublist
  have b : (res j ys).Nodup := ny.sublist List.filter_sublist
  have g : Cover (res i xs) (res j ys) (res d ds) (res s ss) := by
    intro x hx y hy
    obtain ⟨mx,px⟩ := List.mem_filter.mp hx
    obtain ⟨my,py⟩ := List.mem_filter.mp hy
    have := beq_iff_eq.mp px
    have := beq_iff_eq.mp py
    rcases c x mx y my with h|h
    · exact .inl (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
    · exact .inr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
  unfold nr at lx ly
  exact (quota a b g (by omega) (by omega)).2.1 lx (by omega)

private theorem incidence {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (ld : ds.length=19) (ls : ss.length=19)
    (lx : nr 1 xs=10 ∧ nr 2 xs=10) (ly : nr 1 ys=9 ∧ nr 2 ys=9) :
    34 ≤ nr 0 ds + nr 0 ss := by
  have p := total ds
  have q := total ss
  have u := cost nx ny c 1 1 0 2 rfl rfl lx.1 ly.1
  have v := cost nx ny c 1 2 1 0 rfl rfl lx.1 ly.2
  have w := cost nx ny c 2 1 2 0 rfl rfl lx.2 ly.1
  have z := cost nx ny c 2 2 0 1 rfl rfl lx.2 ly.2
  omega

private theorem count_of_perm {u v : List Int} (p : u.Perm v) (i : Int) : nr i u = nr i v :=
  (p.filter (fun t => t%3==i)).length_eq

variable {qs : List Cell} {i j : Nat} {a v A : Int}

theorem Start.no_three (b : Start qs i j a)
    (l : 9*3<A) (h : A≤37) (e : A%2=1)
    (x : (X qs i a).Perm (fullChain A 3))
    (y : (moved (R qs j) v).Perm (fullRows A 3)) : False := by
  let gs := groupAt qs i (1-j)
  let ds := diff gs a (j+v)
  let ss := plus gs a (j+v)
  have nx : (X qs i a).Nodup := b.ax.nd
  have ny : (moved (R qs j) v).Nodup := by
    have nr : (R qs j).Nodup := shifted_nd _ _ _
    rw [moved,List.Nodup,List.pairwise_map]
    exact nr.imp (by intros; omega)
  have dx : ds=(D qs i j a).map (·-v) := by
    simp only [ds,gs,D,diff,Spacing.D,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c hc
    omega
  have sx : ss=(S qs i j a).map (·-v) := by
    simp only [ss,gs,S,plus,Spacing.S,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c hc
    omega
  have c : Cover (X qs i a) (moved (R qs j) v) ds ss := by
    intro t ht u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    rw [dx,sx]
    rcases b.xr _ ht _ hr with d|s
    · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,s,by omega⟩)
  have counts : (nr 1 (X qs i a)=10 ∧ nr 2 (X qs i a)=10) ∧
      (nr 1 (moved (R qs j) v)=9 ∧ nr 2 (moved (R qs j) v)=9) := by
    rw [count_of_perm x,count_of_perm x,count_of_perm y,count_of_perm y]
    have ne : A≠33 := by
      rintro rfl
      exact (by decide : ¬ (fullChain 33 3).Nodup) (x.nodup nx)
    rcases (show A=29 ∨ A=31 ∨ A=35 ∨ A=37 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
  have lower := incidence nx ny c (by rw [dx,List.length_map,b.dl])
    (by rw [sx,List.length_map,b.sl]) counts.1 counts.2
  have upper : nr 0 ds+nr 0 ss ≤ 33 := by
    change Spacing.score qs ((i+(1-j))%2) (37+a) (37+(j+v)) ≤ 33
    have bound := mod_three_one_repeat b.ok b.dom b.bal b.total.1 (37+a) (37+(j+v))
    rcases (show (i+(1-j))%2=0 ∨ (i+(1-j))%2=1 by omega) with eq|eq
    · rw [eq]; exact bound.1
    · rw [eq]; exact bound.2
  omega

variable {z r d s : Int}

theorem Regular.unit (w : Regular qs i j a z r d s) :
    ∃ v A : Int, v%2=0 ∧ 19≤A ∧ A≤37 ∧ A%2=1 ∧
      (X qs i a).Perm (fullChain A 1) ∧ (moved (R qs j) v).Perm (fullRows A 1) := by
  obtain ⟨v,g,A,p,step,l,h,e,x,y⟩ := w.rows
  rcases step with rfl|rfl
  · have k : 19≤A := by
      have nd := x.nodup w.1.b.ax.nd
      rcases (show A=11 ∨ A=13 ∨ A=15 ∨ A=17 ∨ 19≤A by omega) with
        rfl|rfl|rfl|rfl|u
      · exact False.elim ((by decide : ¬(fullChain 11 1).Nodup) nd)
      · exact False.elim ((by decide : ¬(fullChain 13 1).Nodup) nd)
      · exact False.elim ((by decide : ¬(fullChain 15 1).Nodup) nd)
      · exact False.elim ((by decide : ¬(fullChain 17 1).Nodup) nd)
      exact u
    exact ⟨v,A,p,k,h,e,x,y⟩
  · exact (w.1.b.no_three l h e x y).elim

end Queen75.Third
