import Queen75.NineteenBoard
import Queen75.FullAccounting

/-!
# Energy of the 39 by 38 board

The two diagonal permutations give the coordinate energy of each
colour by the parallelogram identity. The only repeated row is zero.
After translation the columns add the energy of the shifted board and
the squares of two repeated occurrences, which may coincide.
-/
namespace Queen75.Nineteen
open Queen75.BoardReflection
open Queen75.Even (sq perm_sum)

private theorem colour_energy {gs : List Cell} {a : Int}
    (p : ((diff gs a 0).map Neg.neg).Perm (plus gs a 0)) :
    sq (plus gs a 0) =
      sq (coords (gs.map Prod.fst) a) + sq (coords (gs.map Prod.snd) 0) := by
  let ps := gs.map (Spacing.move (37+a) (37+0))
  have d : Even.D ps = (diff gs a 0).map Neg.neg := by
    simp only [ps,Even.D,diff,Spacing.D,List.map_map,Function.comp_def]
    exact List.map_congr_left (by intro q _; omega)
  have s : Even.S ps = plus gs a 0 := by
    simp only [ps,Even.S,plus,Spacing.S,List.map_map,Function.comp_def]
    exact List.map_congr_left (by intro q _; omega)
  have x : Even.X ps = coords (gs.map Prod.fst) a := by
    simp only [ps,Even.X,coords,List.map_map,Function.comp_def,Spacing.move]
  have y : Even.Y ps = coords (gs.map Prod.snd) 0 := by
    simp only [ps,Even.Y,coords,List.map_map,Function.comp_def,Spacing.move]
  have e := (Even.energy ps).2.2
  have eq : sq ((diff gs a 0).map Neg.neg) = sq (plus gs a 0) := perm_sum (p.map _)
  rw [d,eq,s,x,y] at e
  omega

private theorem parity_parts {α : Type} (f : α → Nat) (xs : List α)
    (u v : Nat) (hu : u ≤ 1) (hv : v ≤ 1) (ne : u ≠ v) :
    (byParity f xs u ++ byParity f xs v).Perm xs := by
  have e : (fun q => !(f q%2 == u)) = (fun q => f q%2 == v) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    omega
  have p := List.filter_append_perm (fun q => f q%2 == u) xs
  rw [e] at p
  exact p

private theorem coord_split {xs ys zs : List Nat} (p : (xs ++ ys).Perm zs) (a : Int) :
    sq (coords xs a) + sq (coords ys a) = sq (coords zs a) := by
  apply (Full.perm_moments _).2
  unfold coords
  rw [← List.map_append]
  exact p.map _

private theorem unshift (xs : List Nat) : coords xs 0 = Full.axis xs := by
  simp [coords,Full.axis,Spacing.shift]

private theorem shift_energy (xs : List Nat) (a : Int) :
    sq (coords xs a) = sq (Full.axis xs) + 2*(-a*(Full.axis xs).sum) +
      (xs.length:Int)*((-a)*(-a)) := by
  have eq : coords xs a = (Full.axis xs).map (·+ -a) := by
    simp only [coords,Full.axis,Spacing.shift,List.map_map,Function.comp_def]
    exact List.map_congr_left (by intro q _; unfold Spacing.shift; omega)
  rw [eq,(Full.sq_translation _ _).2,Full.axis,List.length_map]

variable {qs : List Cell} {i j : Nat} {a : Int}

theorem Board.groups (d : Board qs i j a) :
    (first qs i j ++ second qs i j).Perm qs := by
  have := d.ci
  exact parity_parts squareSum qs ((i+j)%2) ((1-i+j)%2) (by omega) (by omega) (by omega)

theorem Board.diagonal_energy (d : Board qs i j a) :
    sq (K qs i j a) + sq (H qs i j a) =
    sq (coords (qs.map Prod.fst) a) + sq (Full.qY qs) := by
  have axes (f : Cell → Nat) (t : Int) :
      sq (coords ((first qs i j).map f) t) + sq (coords ((second qs i j).map f) t) =
      sq (coords (qs.map f) t) := by
    apply coord_split
    rw [← List.map_append]
    exact d.groups.map f
  have y := axes Prod.snd 0
  rw [unshift (qs.map Prod.snd)] at y
  rw [K,H,colour_energy d.permK,colour_energy d.permH,Full.qY,← axes Prod.fst a,← y]
  omega

theorem Board.vacant_energy (d : Board qs i j a) :
    2 * sq (Z qs i a) + sq (T qs i a) + sq (R qs j) =
    sq (coords (vacant 75 (qs.map Prod.fst)) a) + sq (Full.rows qs) := by
  have vacant (ts : List Nat) (t : Int) (m : Nat) (hm : m ≤ 1) :
      sq (coords (Spacing.linesOf ts m) t) + sq (coords (Spacing.linesOf ts (1-m)) t) =
      sq (coords (vacant 75 ts) t) :=
    coord_split (parity_parts id _ _ _ hm (by omega) (by omega)) t
  have x := vacant (qs.map Prod.fst) a i d.ci
  have y := vacant (qs.map Prod.snd) 0 j d.rj
  rw [unshift (Queen75.vacant 75 (qs.map Prod.snd))] at y
  have eq : sq (Z qs i a) = sq (coords (rows qs j) 0) := perm_sum (d.axes.map _)
  change sq (Z qs i a) + sq (T qs i a) = _ at x
  change sq (coords (rows qs j) 0) + sq (R qs j) = sq (Full.rows qs) at y
  omega

private theorem translated_columns {ts : List Nat} (ht : ∀ x ∈ ts, x < 75)
    (lt : ts.length=38) (lv : (vacant 75 ts).length=39) (a : Int) :
    ∃ u ∈ coords ts a, ∃ v ∈ coords ts a,
      sq (coords ts a) + sq (coords (vacant 75 ts) a) =
        35150 + 75*(a*a) + u*u + v*v := by
  obtain ⟨r,sub,_,len,sum,energy⟩ := Full.accounting ht
  have lr : r.length=2 := by omega
  have shifted : r.map (·+ -a) ⊆ coords ts a := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (sub hz)
    exact List.mem_map.mpr ⟨n,hn,by unfold Spacing.shift; omega⟩
  have s := (Full.sq_translation r (-a)).2
  rw [lr,← sum] at s
  obtain ⟨u,v,eq⟩ : ∃ u v, r.map (·+ -a) = [u,v] := by
    have l : (r.map (·+ -a)).length=2 := by rw [List.length_map,lr]
    revert l
    generalize r.map (·+ -a) = w
    intro l
    cases w with
    | nil => simp at l
    | cons u w =>
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by rw [List.length_cons] at l; omega)
      exact ⟨u,v,rfl⟩
  rw [eq] at shifted s
  refine ⟨u,shifted (by simp),v,shifted (by simp),?_⟩
  rw [shift_energy,shift_energy,lt,lv]
  rw [show sq [u,v] = u*u+v*v by simp [sq]] at s
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_add] at s ⊢
  omega

/-- Exact identity including both repeated column occurrences. -/
theorem Board.energy (d : Board qs i j a) :
    ∃ u ∈ coords (qs.map Prod.fst) a, ∃ v ∈ coords (qs.map Prod.fst) a,
      2 * sq (Z qs i a) + sq (T qs i a) + sq (R qs j) +
        sq (K qs i j a) + sq (H qs i j a) = 70300 + 75*(a*a) + u*u + v*v := by
  have lx := d.basis.nx
  rw [Full.cols,Full.axis,List.length_map] at lx
  obtain ⟨u,hu,v,hv,xx⟩ := translated_columns (ts:=qs.map Prod.fst) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (d.basis.ok.2 _ hq).1) (by rw [List.length_map,d.basis.len]) lx a
  refine ⟨u,hu,v,hv,?_⟩
  have yy := d.basis.ey
  have ll := d.diagonal_energy
  have vv := d.vacant_energy
  omega

theorem Board.lower (d : Board qs i j a) :
    70300 ≤ 2 * sq (Z qs i a) + sq (T qs i a) + sq (R qs j) +
      sq (K qs i j a) + sq (H qs i j a) := by
  obtain ⟨u,_,v,_,eq⟩ := d.energy
  have nn (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  have := nn a
  have := nn u
  have := nn v
  omega

end Queen75.Nineteen
