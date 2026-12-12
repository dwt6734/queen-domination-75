import Queen75.DoubleBoard
import Queen75.NineteenRadii
import Queen75.Even

/-!
# Weighted diagonal bounds in the double twenty case

For each colour the two diagonal weights at a queen are charged to
its coordinates. A vacant coordinate has no queen charge. If a line
occurs several times, each extra occurrence costs at most F. There is
no sign condition on either of the diagonal weight functions.
-/
namespace Queen75.Double
open Queen75.BoardReflection Queen75.Radii

def tot (f : Nat → Int) (xs : List Int) : Int := (xs.map (fun x => f x.natAbs)).sum

def charge (f u : Nat → Int) (x y : Int) : Prop :=
  u (y-x).natAbs + u (y+x).natAbs ≤ f x.natAbs + f y.natAbs

def universe55 := (List.range 111).map (fun n : Nat => (n:Int) - 55)

theorem tot_perm (f : Nat → Int) {xs ys : List Int} (p : xs.Perm ys) :
    tot f xs = tot f ys := Even.perm_sum (p.map _)

theorem tot_append (f : Nat → Int) (xs ys : List Int) :
    tot f (xs ++ ys) = tot f xs + tot f ys := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.add_assoc]

theorem tot_bounds (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    (xs : List Int) : 0 ≤ tot f xs ∧ tot f xs ≤ (xs.length:Int) * F := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := bounds x.natAbs
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul] at ih ⊢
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

private theorem coord_split (f : Nat → Int) {xs ys zs : List Nat}
    (p : (xs ++ ys).Perm zs) (a : Int) :
    tot f (coords xs a) + tot f (coords ys a) = tot f (coords zs a) := by
  rw [← tot_append]
  apply tot_perm
  unfold coords
  rw [← List.map_append]
  exact p.map _

private theorem colour_charge (f u : Nat → Int) {gs : List Cell} {a b : Int}
    (hf : ∀ q ∈ gs, charge f u (Spacing.shift (37+a) q.1) (Spacing.shift (37+b) q.2)) :
    tot u (diff gs a b) + tot u (plus gs a b) ≤
      tot f (coords (gs.map Prod.fst) a) + tot f (coords (gs.map Prod.snd) b) := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons q gs ih =>
    have e := hf q List.mem_cons_self
    have h := ih (fun w hw => hf w (List.mem_cons_of_mem _ hw))
    unfold charge at e
    simp only [tot,coords,diff,plus,Spacing.D,Spacing.S,List.map_cons,List.sum_cons,Spacing.move] at h ⊢
    omega

private theorem coords_nd {xs : List Nat} (nd : xs.Nodup) (a : Int) :
    (coords xs a).Nodup := by
  rw [coords,List.Nodup,List.pairwise_map]
  apply nd.imp
  intro x y h
  change Spacing.shift (37+a) x ≠ Spacing.shift (37+a) y
  unfold Spacing.shift
  omega

private theorem whole_bound (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    {a : Int} (ha : -18 ≤ a ∧ a ≤ 18) :
    tot f (coords (List.range 75) a) ≤ tot f universe55 := by
  have s : coords (List.range 75) a ⊆ universe55 := by
    intro z hz
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hu
    unfold Spacing.shift at e
    exact List.mem_map.mpr ⟨(z+55).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨r,pr⟩ := Even.extraction _ _ (coords_nd List.nodup_range a) s
  rw [tot_perm f pr,tot_append]
  have := (tot_bounds f F bounds r).1
  omega

/-- Counting repeated occurrences also works if a coordinate is used more
than twice. The number of repeats is the small vacancy count minus 17. -/
private theorem axis_bound (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    {ts : List Nat} (len : ts.length=38) {i : Nat} (hi : i ≤ 1)
    (li : (Spacing.linesOf ts i).length=20) {a : Int} (ha : -18 ≤ a ∧ a ≤ 18) :
    tot f (coords ts a) + tot f (coords (Spacing.linesOf ts i) a) +
      tot f (coords (Spacing.linesOf ts (1-i)) a) ≤
      tot f universe55 + (((coords (Spacing.linesOf ts (1-i)) a).length - 17 : Nat) : Int) * F := by
  let os := (List.range 75).filter ts.contains
  have nd : os.Nodup := List.nodup_range.sublist List.filter_sublist
  have s : coords os a ⊆ coords ts a := by
    intro z hz
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨u,List.contains_iff_mem.mp (List.mem_filter.mp hu).2,e⟩
  obtain ⟨r,pr⟩ := Even.extraction _ _ (coords_nd nd a) s
  have wh : (os ++ vacant 75 ts).Perm (List.range 75) := List.filter_append_perm ts.contains _
  have sp : (Spacing.linesOf ts i ++ Spacing.linesOf ts (1-i)).Perm (vacant 75 ts) :=
    parity_parts id _ _ _ hi (by omega) (by omega)
  have lr : r.length = (coords (Spacing.linesOf ts (1-i)) a).length - 17 := by
    have l1 := pr.length_eq
    have l2 := wh.length_eq
    have l3 := sp.length_eq
    simp only [List.length_append,coords,List.length_map,List.length_range] at l1 l2 l3 ⊢
    omega
  have h := (tot_bounds f F bounds r).2
  rw [lr] at h
  have := whole_bound f F bounds ha
  have := coord_split f sp a
  have := coord_split f wh a
  rw [tot_perm f pr,tot_append]
  omega

variable {qs : List Cell} {i j : Nat} {a b : Int}

theorem Board.groups (d : Board qs i j a b) :
    (first qs i j ++ second qs i j).Perm qs := by
  have := d.ci
  exact parity_parts squareSum qs ((i+j)%2) ((1-i+j)%2) (by omega) (by omega) (by omega)

/-- Dual bound for any integral coordinate and diagonal weights. -/
theorem Board.dual (d : Board qs i j a b) (f u v : Nat → Int) (F : Int)
    (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    (hf : ∀ q ∈ first qs i j, charge f u (Spacing.shift (37+a) q.1) (Spacing.shift (37+b) q.2))
    (hs : ∀ q ∈ second qs i j, charge f v (Spacing.shift (37+a) q.1) (Spacing.shift (37+b) q.2)) :
    2 * tot u (K qs i j a b) + tot v (D qs i j a b) + tot v (S qs i j a b) +
    tot f (T qs i a) + tot f (R qs j b) + 2 * tot f (Z qs i a) ≤
    2 * tot f universe55 + (((T qs i a).length + (R qs j b).length - 34 : Nat) : Int) * F := by
  have l : qs.length = 38 := by
    rw [← d.groups.length_eq,List.length_append,d.firstLen,d.secondLen]
  have axes (w : Cell → Nat) (t : Int) :
      tot f (coords ((first qs i j).map w) t) + tot f (coords ((second qs i j).map w) t) =
      tot f (coords (qs.map w) t) := by
    apply coord_split
    rw [← List.map_append]
    exact d.groups.map w
  have x := axes Prod.fst a
  have y := axes Prod.snd b
  have cf := colour_charge f u hf
  rw [tot_perm u d.permK] at cf
  have cs := colour_charge f v hs
  have cx := axis_bound f F bounds (ts:=qs.map Prod.fst) (by rw [List.length_map,l]) d.ci d.x20 d.alpha
  have cy := axis_bound f F bounds (ts:=qs.map Prod.snd) (by rw [List.length_map,l]) d.rj d.y20 d.beta
  change tot f (coords (qs.map Prod.fst) a) + tot f (Z qs i a) + tot f (T qs i a) ≤
    tot f universe55 + (((T qs i a).length - 17 : Nat) : Int) * F at cx
  change tot f (coords (qs.map Prod.snd) b) + tot f (coords (rows qs j) b) + tot f (R qs j b) ≤
    tot f universe55 + (((R qs j b).length - 17 : Nat) : Int) * F at cy
  have z : tot f (Z qs i a) = tot f (coords (rows qs j) b) := tot_perm f d.both.axes
  rw [← z] at cy
  have count : (((T qs i a).length + (R qs j b).length - 34 : Nat) : Int) =
      (((T qs i a).length - 17 : Nat) : Int) + (((R qs j b).length - 17 : Nat) : Int) := by
    have := d.grid.lt
    have := d.grid.lr
    omega
  rw [count,Int.add_mul]
  unfold K D S
  unfold K at cf
  omega

variable {zs ks : List Nat} {q : Cell}

private theorem Board.marginal (d : Board qs i j a b) (pz : (Z qs i a).Perm (signs zs))
    (h : q ∈ qs) :
    let x := Spacing.shift (37+a) q.1
    let y := Spacing.shift (37+b) q.2
    x.natAbs ≤ 55 ∧ y.natAbs ≤ 55 ∧ x.natAbs ∉ zs ∧ y.natAbs ∉ zs := by
  have al := d.alpha
  have be := d.beta
  obtain ⟨qx,qy⟩ := d.ok.2 _ h
  obtain ⟨hx,_,hy,_⟩ := d.avoids h
  dsimp only
  refine ⟨?_,?_,fun e => hx (pz.symm.subset (Nineteen.signs_abs.mpr e)),
    fun e => hy (pz.symm.subset (Nineteen.signs_abs.mpr e))⟩ <;> unfold Spacing.shift <;> omega

theorem Board.first_marginal (d : Board qs i j a b) (pz : (Z qs i a).Perm (signs zs))
    (pk : (K qs i j a b).Perm (0 :: signs ks)) (h : q ∈ first qs i j) :
    let x := Spacing.shift (37+a) q.1
    let y := Spacing.shift (37+b) q.2
    x.natAbs ≤ 55 ∧ y.natAbs ≤ 55 ∧ x.natAbs ∉ zs ∧ y.natAbs ∉ zs ∧
      (y-x).natAbs ∈ 0::ks ∧ (y+x).natAbs ∈ 0::ks := by
  have lab {z : Int} (hz : z ∈ K qs i j a b) : z.natAbs ∈ 0::ks := by
    rcases List.mem_cons.mp (pk.subset hz) with rfl|hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Nineteen.signs_abs.mp hm)
  obtain ⟨hx,hy,nx,ny⟩ := d.marginal pz (List.mem_filter.mp h).1
  exact ⟨hx,hy,nx,ny,lab (d.permK.subset (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,h,rfl⟩,rfl⟩)),
    lab (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,h,rfl⟩,rfl⟩)⟩

theorem Board.second_marginal (d : Board qs i j a b) (pz : (Z qs i a).Perm (signs zs))
    (h : q ∈ second qs i j) :
    let x := Spacing.shift (37+a) q.1
    let y := Spacing.shift (37+b) q.2
    x.natAbs ≤ 55 ∧ y.natAbs ≤ 55 ∧ x.natAbs ∉ zs ∧ y.natAbs ∉ zs ∧ x%2 ≠ y%2 := by
  obtain ⟨hx,hy,nx,ny⟩ := d.marginal pz (List.mem_filter.mp h).1
  have hp := d.grid.pd (Spacing.shift (37+b) q.2 - Spacing.shift (37+a) q.1)
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,h,rfl⟩,rfl⟩)
  exact ⟨hx,hy,nx,ny,by omega⟩

end Queen75.Double
