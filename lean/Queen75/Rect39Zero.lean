import Queen75.Rect39Sums
import Queen75.FortyEnd

/-!
# Closing the zero-sum branch of the 39 by 37 profile

The reflected 40th column need not be an actual vacant board
column. The argument below only uses its radius, the four covers,
and monotonicity of the square sum upon adjoining it.
-/
namespace Queen75.Rect39
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
open Queen75.Even (sq)
set_option maxHeartbeats 2000000
variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem Board.jk (b : Board qs i j a) (z : U qs i j a = 0) :
    (J qs i j a).Nodup ∧ (J qs i j a).Perm (K qs i j a) := by
  have g := b.grid
  have zero := zero_iff.mp z
  obtain ⟨l,_,c,_⟩ := g.extend zero (b.no_origin z)
  have t : Cover (mirror (T qs i a)) (Y qs j)
      (distinct (J qs i j a)) (distinct (J qs i j a)) :=
    fun x hx y hy => (c _ hx _ hy).imp mem_distinct.mpr mem_distinct.mpr
  have nt : (mirror (T qs i a)).Nodup := nd_distinct _
  have q := Spacing.two_directions nt g.ny (by rw [l]; decide) (by rw [g.ly]; decide) t
  rw [l,g.ly] at q
  have nd := nd_min (l:=J qs i j a) (by rw [g.lj]; omega)
  have same := reflected g.nx g.nr g.xx g.xr g.lx g.lr g.lj g.lk zero
  obtain ⟨w,p⟩ := Even.extraction (J qs i j a) (K qs i j a) nd
    (fun x hx => (same x).mp hx)
  have := p.length_eq
  rw [List.length_append,g.lj,g.lk] at this
  rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil] at p
  exact ⟨nd,p.symm⟩

-- The shifted square-sum accounting follows the 40-column proof
-- in FortyBoard, with two repeated occurrences on the actual board.
private theorem colour_energy {gs : List Cell}
    (p : (diff gs a 0).Perm (plus gs a 0)) :
    sq (diff gs a 0) =
      sq (coords (gs.map Prod.fst) a) + sq (coords (gs.map Prod.snd) 0) := by
  let ps := (gs.map (Spacing.move (37+a) (37+0))).map Prod.swap
  have d : Even.D ps = diff gs a 0 := by
    simp only [ps,Even.D,diff,Spacing.D,List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
  have s : Even.S ps = plus gs a 0 := by
    simp only [ps,Even.S,plus,Spacing.S,List.map_map,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
  have y : Even.X ps = coords (gs.map Prod.snd) 0 := by
    simp only [ps,Even.X,coords,List.map_map,Function.comp_def,Spacing.move,Prod.fst_swap]
  have x : Even.Y ps = coords (gs.map Prod.fst) a := by
    simp only [ps,Even.Y,coords,List.map_map,Function.comp_def,Spacing.move,Prod.snd_swap]
  have e := (Even.energy ps).2.2
  have eq : sq (diff gs a 0) = sq (plus gs a 0) := Even.perm_sum (p.map _)
  rw [d,s,x,y] at e
  omega

private theorem coord_split {xs ys zs : List Nat} (p : (xs ++ ys).Perm zs) (a : Int) :
    sq (coords xs a) + sq (coords ys a) = sq (coords zs a) := by
  apply (Full.perm_moments _).2
  unfold coords
  rw [← List.map_append]
  exact p.map _

private theorem shift_energy (xs : List Nat) (a : Int) :
    sq (coords xs a) = sq (Full.axis xs) + 2*(-a*(Full.axis xs).sum) +
      (xs.length:Int)*((-a)*(-a)) := by
  have eq : coords xs a = (Full.axis xs).map (·+ -a) := by
    simp only [coords,Full.axis,Spacing.shift,List.map_map,Function.comp_def]
    exact List.map_congr_left (by intro q _; unfold Spacing.shift; omega)
  rw [eq,(Full.sq_translation _ _).2,Full.axis,List.length_map]

private theorem shifted_bound {ts : List Nat} (ht : ∀ x ∈ ts, x < 75)
    (lt : ts.length=38) (lv : (vacant 75 ts).length=39) (a : Int) :
    35150 ≤ sq (coords ts a) + sq (coords (vacant 75 ts) a) := by
  obtain ⟨r,_,_,len,sum,energy⟩ := Full.accounting ht
  have lr : r.length=2 := by omega
  have s := (Full.sq_translation r (-a)).2
  rw [lr,← sum] at s
  have nn (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  have nonneg (xs : List Int) : 0 ≤ sq xs := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih => exact Int.add_nonneg (nn x) ih
  have := nonneg (r.map (·+ -a))
  have := nn a
  rw [shift_energy,shift_energy,lt,lv]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_add] at s ⊢
  omega

private theorem Board.lower (b : Board qs i j a) (z : U qs i j a = 0) :
    70300 ≤ sq (X qs i a) + sq (mirror (T qs i a)) + sq (Y qs j) + sq (R qs j) +
        sq (H qs i j a) + sq (J qs i j a) := by
  have x := shifted_bound (ts:=qs.map Prod.fst) (by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    exact (b.ok.2 q hq).1) (by rw [List.length_map,b.len]) b.col_len a
  have y : sq (coords (qs.map Prod.snd) 0) + sq (Full.rows qs) = 35150 := b.row_account.2
  have qsplit (f : Cell → Nat) :
      ((groupAt qs i j).map f ++ (groupAt qs i (1-j)).map f).Perm (qs.map f) := by
    rw [← List.map_append]
    exact b.colours.map _
  rw [← coord_split b.col_parts,← coord_split (qsplit Prod.fst)] at x
  rw [← (Full.perm_moments b.row_parts).2,← coord_split (qsplit Prod.snd)] at y
  obtain ⟨_,⟨t,_,p⟩,_⟩ := b.grid.extend (zero_iff.mp z) (b.no_origin z)
  have e : sq (mirror (T qs i a)) = (-t)*(-t)+sq (T qs i a) :=
    Even.perm_sum (p.map fun z => z*z)
  rw [e,H,J,colour_energy (b.ax.labels 0),colour_energy (b.jk z).2]
  unfold X T
  have := nonneg (-t)
  omega

private theorem label_bound (ok : Legal 75 qs) (ab : -1 ≤ a ∧ a ≤ 1)
    {x : Int} (hx : x ∈ diff (groupAt qs i j) a 0) : -75 ≤ x ∧ x ≤ 75 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  obtain ⟨qx,qy⟩ := ok.2 q (List.mem_filter.mp hq).1
  simp only [Spacing.move,Spacing.shift] at e
  omega

private theorem Board.enlarged (b : Board qs i j a) (z : U qs i j a = 0) :
    ∃ Z W P Q L M : List Int, Forty.Grid Z W P Q L M := by
  have g := b.grid
  have zero := zero_iff.mp z
  obtain ⟨l,_,c,d⟩ := g.extend zero (b.no_origin z)
  have nt : (mirror (T qs i a)).Nodup := nd_distinct _
  have st := mirror_symm (T qs i a)
  have xt : 0 ∉ mirror (T qs i a) := by simpa [mem_mirror] using b.no_origin z
  have xx := symmetric_no_zero g.nx g.xx (by rw [g.lx])
  have sum : (mirror (T qs i a)).sum = 0 := by
    simpa using Full.odd_sum nt st id (fun _ => rfl)
  have j0 : j=0 := by have := b.u_parity; omega
  have := b.ci
  have py : ∀ y ∈ Y qs j, y%2=1 := by intro y hy; have := shifted_range hy; omega
  have pr : ∀ y ∈ R qs j, y%2=0 := by intro y hy; have := shifted_range hy; omega
  have by' : ∀ y ∈ Y qs j, -37 ≤ y ∧ y ≤ 37 := by
    intro y hy; have := shifted_range hy; omega
  have br : ∀ y ∈ R qs j, -37 ≤ y ∧ y ≤ 37 := by
    intro y hy; have := shifted_range hy; omega
  have bh : ∀ y ∈ H qs i j a, -75 ≤ y ∧ y ≤ 75 := fun _ h => label_bound b.ok (b.centre z) h
  have bj : ∀ y ∈ J qs i j a, -75 ≤ y ∧ y ≤ 75 := fun _ h => label_bound b.ok (b.centre z) h
  have sx := b.row_sum
  have el := b.lower z
  have pt : ∀ x ∈ mirror (T qs i a), x%2=1-((i:Int)-(37+a))%2 := by
    intro x hx
    rcases mem_mirror.mp hx with h|h <;> have := shifted_range h <;> omega
  rcases (show ((i:Int)-(37+a))%2=0 ∨ ((i:Int)-(37+a))%2=1 by omega) with e|e
  · refine ⟨_,_,_,_,_,_,g.lx,l,g.ly,g.lr,g.lh,g.lj,g.nx,nt,g.ny,g.nr,g.nh,(b.jk z).1,
      g.xx,st,xx,xt,?_,?_,py,pr,?_,?_,g.bx,b.t_bound z,by',br,bh,bj,g.xy,c,
      (g.common zero).1,d,g.sx,sum,by omega,el⟩
    · intro x hx; have := shifted_range hx; omega
    · intro x hx; have := pt _ hx; omega
    · intro x hx; have := label_parity hx; omega
    · intro x hx; have := label_parity hx; omega
  · refine ⟨_,_,_,_,_,_,l,g.lx,g.ly,g.lr,g.lj,g.lh,nt,g.nx,g.ny,g.nr,(b.jk z).1,g.nh,
      st,g.xx,xt,xx,?_,?_,py,pr,?_,?_,b.t_bound z,g.bx,by',br,bj,bh,c,g.xy,
      d,(g.common zero).1,sum,g.sx,by omega,by omega⟩
    · intro x hx; have := pt _ hx; omega
    · intro x hx; have := shifted_range hx; omega
    · intro x hx; have := label_parity hx; omega
    · intro x hx; have := label_parity hx; omega

/-- Elimination of the entire U = 0 branch, including the artificial
fortieth column when the axis itself is not vacant. -/
theorem Board.nonzero (b : Board qs i j a) : U qs i j a ≠ 0 := by
  intro z
  obtain ⟨_,_,_,_,_,_,g⟩ := b.enlarged z
  obtain ⟨_,_,c⟩ := g.reduce
  exact c.impossible

theorem target_reduction :
    ExcludePattern ((20,19),(19,18)) ↔
      ∀ qs i j a, Board qs i j a → U qs i j a ≠ 0 → False := by
  constructor
  · intro h qs i j a b _
    have := b.ci
    have := b.rj
    have x := b.x20
    have y := b.y19
    have t := b.t19
    have r := b.r18
    apply h qs b.ok b.len _ b.dom
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp only [profile,sizes,Prod.mk.injEq,Nat.reduceSub] at x y t r ⊢ <;> omega
  · intro h qs ok len pat dom
    obtain ⟨i,j,a,b⟩ := board ok len pat dom
    exact h qs i j a b b.nonzero

end Queen75.Rect39
