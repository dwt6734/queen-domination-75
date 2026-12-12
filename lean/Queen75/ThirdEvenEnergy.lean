import Queen75.ThirdEvenAxis

/-!
# Combining the two colours of a band

The row axis has no repeats.  One of the twenty entries from the even
column list is absent from the even row list.  Each repeated column
costs at most F, and there is at most one such occurrence.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Radii
open Queen75.Double (tot tot_append tot_perm tot_bounds charge universe55)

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
than twice. The vacancy count beyond 37 equals the number of extra occurrences. -/
private theorem axis_bound (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    {ts : List Nat} (len : ts.length=38) {i : Nat} (hi : i ≤ 1)
    {a : Int} (ha : -18 ≤ a ∧ a ≤ 18) :
    tot f (coords ts a) + tot f (coords (Spacing.linesOf ts i) a) +
      tot f (coords (Spacing.linesOf ts (1-i)) a) ≤
      tot f universe55 + (((Spacing.linesOf ts i).length + (Spacing.linesOf ts (1-i)).length - 37 : Nat) : Int) * F := by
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
  have lr : r.length = (Spacing.linesOf ts i).length + (Spacing.linesOf ts (1-i)).length - 37 := by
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

variable {qs : List Cell} {i j m : Nat} {a q h A : Int}

private theorem Tableau.groups (d : Tableau qs i j a q h A m) :
    (groupAt qs i j ++ groupAt qs i (1-j)).Perm qs := by
  have := d.b.rj
  exact parity_parts squareSum qs ((i+j)%2) ((i+(1-j))%2) (by omega) (by omega) (by omega)

theorem Tableau.dual (d : Tableau qs i j a q h A m)
    (f u v : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    (hf : ∀ c ∈ groupAt qs i j,
      charge f u (Spacing.shift (37+a) c.1) (Spacing.shift (37+(j+q)) c.2))
    (hs : ∀ c ∈ groupAt qs i (1-j),
      charge f v (Spacing.shift (37+a) c.1) (Spacing.shift (37+(j+q)) c.2)) :
    2 * tot u (Hb qs i j a q) + tot v (Db qs i j a q) + tot v (Sb qs i j a q) +
    tot f (T qs i a) + tot f (Rb qs j q) + 2 * tot f (X qs i a) ≤
    2 * tot f universe55 + (((T qs i a).length - 17 : Nat) : Int) * F + f h.natAbs := by
  have l : qs.length = 38 := by
    rw [← d.groups.length_eq,List.length_append,d.b.ax.num,d.b.second]
  have axes (w : Cell → Nat) (t : Int) :
      tot f (coords ((groupAt qs i j).map w) t) +
        tot f (coords ((groupAt qs i (1-j)).map w) t) =
      tot f (coords (qs.map w) t) := by
    apply coord_split
    rw [← List.map_append]
    exact d.groups.map w
  have x := axes Prod.fst a
  have y := axes Prod.snd (j+q)
  have cf := colour_charge f u hf
  rw [← tot_perm u (d.b.ax.labels _)] at cf
  have cs := colour_charge f v hs
  have r := d.radius
  have ql := d.q_bound
  have cx := axis_bound f F bounds (ts:=qs.map Prod.fst) (by rw [List.length_map,l]) d.b.ci d.b.centre
  have cy := axis_bound f F bounds (ts:=qs.map Prod.snd) (by rw [List.length_map,l])
    d.b.rj (a:=j+q) (by omega)
  change tot f (coords (qs.map Prod.fst) a) + tot f (X qs i a) + tot f (T qs i a) ≤
    tot f universe55 + (((vc qs i + vc qs (1-i) - 37) : Nat) : Int) * F at cx
  change tot f (coords (qs.map Prod.snd) (j+q)) +
    tot f (coords (rows qs j) (j+q)) + tot f (Rb qs j q) ≤
    tot f universe55 + (((vr qs j + vr qs (1-j) - 37) : Nat) : Int) * F at cy
  have e : vc qs i + vc qs (1-i) - 37 = (T qs i a).length - 17 := by
    rw [d.b.x20,T,coords,List.length_map]
    change 20 + vc qs (1-i) - 37 = vc qs (1-i) - 17
    omega
  rw [e] at cx
  rw [d.b.y19,d.b.r18,show 19 + 18 - 37 = 0 by decide,Int.natCast_zero,Int.zero_mul] at cy
  have z : tot f (X qs i a) = f h.natAbs + tot f (coords (rows qs j) (j+q)) := by
    rw [tot_perm _ d.py,shift_rows]
    rfl
  unfold Hb Db Sb
  omega

theorem Trial.checked (c : Trial) {a : Nat} (ok : testBound c a m = true)
    {x y : Nat} (hy : y ≤ m) (h : x ≤ y)
    (nx : x ∉ radii a ∨ y ∉ radii a) :
    (lab a (y-x) → lab a (y+x) → c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y) ∧
    (x%2 ≠ y%2 → c.v (y-x) + c.v (y+x) ≤ c.f x + c.f y) := by
  obtain ⟨hv,ok⟩ := Bool.and_eq_true_iff.mp ok
  have v1 := of_decide_eq_true (List.all_eq_true.mp hv (y-x) (List.mem_range.mpr (by omega)))
  have v2 := of_decide_eq_true (List.all_eq_true.mp hv (y+x) (List.mem_range.mpr (by omega)))
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ok y (List.mem_range.mpr (by omega)))
    x (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem] at hc
  have chk := hc.resolve_left (fun t => nx.elim (fun n => n t.1) (fun n => n t.2))
  exact ⟨fun h1 h2 => chk.2.resolve_left (by simp [h1,h2]),
    fun h => by have := chk.1.resolve_left h; omega⟩

private theorem Trial.ordered (c : Trial) {a : Nat} (ok : testBound c a m = true)
    {x y : Int} (hx : x.natAbs ≤ m) (hy : y.natAbs ≤ m)
    (nx : x.natAbs ∉ radii a) :
    (lab a (y-x).natAbs → lab a (y+x).natAbs → charge c.f c.u x y) ∧
    (x%2 ≠ y%2 → charge c.f c.v x y) := by
  obtain ⟨l,r,le,xy,diag⟩ :
      ∃ l r : Nat, l ≤ r ∧
        ((l = x.natAbs ∧ r = y.natAbs) ∨ (l = y.natAbs ∧ r = x.natAbs)) ∧
        (((y-x).natAbs = r-l ∧ (y+x).natAbs = r+l) ∨
          ((y-x).natAbs = r+l ∧ (y+x).natAbs = r-l)) := by
    by_cases h : x.natAbs ≤ y.natAbs
    · exact ⟨x.natAbs,y.natAbs,h,.inl ⟨rfl,rfl⟩,by omega⟩
    · exact ⟨y.natAbs,x.natAbs,by omega,.inr ⟨rfl,rfl⟩,by omega⟩
  have nr : l ∉ radii a ∨ r ∉ radii a := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl nx
    · exact .inr nx
  have e : c.f x.natAbs + c.f y.natAbs = c.f l + c.f r := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Int.add_comm _ _
  have u := c.checked ok (by omega) le nr
  unfold charge
  rcases diag with ⟨d,s⟩|⟨d,s⟩
  · rw [d,s,e]
    exact ⟨u.1,fun h => u.2 (by omega)⟩
  · rw [d,s,e,Int.add_comm (c.u (r+l)),Int.add_comm (c.v (r+l))]
    exact ⟨fun h1 h2 => u.1 h2 h1,fun h => u.2 (by omega)⟩

private theorem Tableau.available (d : Tableau qs i j a q h A m) {p : Cell} (mp : p ∈ qs) :
    let x := Spacing.shift (37+a) p.1
    let y := Spacing.shift (37+(j+q)) p.2
    x.natAbs ≤ m ∧ y.natAbs ≤ m ∧ x.natAbs ∉ radii A.toNat := by
  have := d.bound
  have al := d.a_bound
  have be := d.q_bound
  have := d.radius
  obtain ⟨px,py⟩ := d.b.ok.2 _ mp
  dsimp only
  refine ⟨by unfold Spacing.shift; omega,by unfold Spacing.shift; omega,?_⟩
  intro bad
  have mem := d.square.symm.subset (Nineteen.signs_abs.mpr bad)
  obtain ⟨t,ht,e⟩ := List.mem_map.mp mem
  unfold Spacing.shift at e
  have eq : t=p.1 := by omega
  subst t
  exact (vacant_mem.mp (List.mem_filter.mp ht).1).2 (List.mem_map_of_mem mp)

private theorem Tableau.label (d : Tableau qs i j a q h A m) {l : Int}
    (hl : l ∈ Hb qs i j a q) : lab A.toNat l.natAbs := by
  obtain ⟨p,f⟩ := d.hb.2.2.2 _ hl
  have := d.radius
  unfold InFrame at f
  simp only [lab,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

theorem Tableau.checked_dual (d : Tableau qs i j a q h A m) (c : Trial) (ok : testBound c A.toNat m) :
    2 * tot c.u (Hb qs i j a q) + tot c.v (Db qs i j a q) + tot c.v (Sb qs i j a q) +
    tot c.f (T qs i a) + tot c.f (Rb qs j q) + 2 * tot c.f (X qs i a) ≤
    2 * tot c.f universe55 + (((T qs i a).length - 17 : Nat) : Int) * c.F + c.f h.natAbs := by
  apply d.dual c.f c.u c.v c.F c.bounds
  · intro p hp
    obtain ⟨x,y,nx⟩ := d.available (List.mem_filter.mp hp).1
    apply (c.ordered ok x y nx).1
    · exact d.label (List.mem_map.mpr ⟨_,List.mem_map_of_mem hp,rfl⟩)
    · exact d.label ((d.b.ax.labels (j+q)).symm.subset
        (List.mem_map.mpr ⟨_,List.mem_map_of_mem hp,rfl⟩))
  · intro p hp
    obtain ⟨x,y,nx⟩ := d.available (List.mem_filter.mp hp).1
    apply (c.ordered ok x y nx).2
    have par : (p.1+p.2)%2=(i+(1-j))%2 := beq_iff_eq.mp (List.mem_filter.mp hp).2
    have := d.b.rj
    have := d.p
    unfold Spacing.shift
    omega

end Queen75.Third
