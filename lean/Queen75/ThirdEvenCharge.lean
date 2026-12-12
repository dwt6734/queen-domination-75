import Queen75.ThirdEvenAxis

/-!
# Charging one rectangle of the even-centred case

This is the single-rectangle version of the double twenty inequality.
Each vacant row gives two points against each nonzero opposite-parity column
radius, so its charge now has coefficient two.
-/
namespace Queen75.Third
open Queen75.Radii Queen75.Imbalance Queen75.BoardReflection
open Queen75.Double (wght B)

private def useful (u z l : Nat) : Bool :=
  l == u + z || l == ((u:Int)-z).natAbs

private theorem hits {x y : Int} {u z : Nat} (hx : x.natAbs = u) (hy : y.natAbs = z)
    {l : Int} (hl : l = y-x ∨ l = y+x) : useful u z l.natAbs = true := by
  rw [useful,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  omega

/-- At fixed absolute coordinates, two distinct points on one
diagonal would have both signs reversed, which requires |x|=|y|. -/
private theorem same_point {a b : Int × Int}
    (hx : a.1.natAbs = b.1.natAbs) (hy : a.2.natAbs = b.2.natAbs)
    (hp : a.1%2 ≠ a.2%2)
    (he : a.2-a.1 = b.2-b.1 ∨ a.2+a.1 = b.2+b.1) : a = b := by
  have h : a.1 = b.1 ∧ a.2 = b.2 := by omega
  exact Prod.ext h.1 h.2

variable {Z T D S : List Int}

/-- Count only cells of the first rectangle. The tag distinguishes a
difference label from a sum label of the same signed value. -/
private theorem rectangle_count (nt : T.Nodup) (sz : Symmetric Z)
    (nz : 0 ∉ Z) {p : Int} (pt : ∀ x ∈ T, x%2=1-p) (pz : ∀ z ∈ Z, z%2=p) (cov : ZI.Cover T Z D S)
    (u z : Nat) (hz : (z:Int) ∈ Z) :
    2 * (T.filter fun t => u == t.natAbs).length ≤
      (D.filter fun d => useful u z d.natAbs).length +
      (S.filter fun s => useful u z s.natAbs).length := by
  let xs := T.filter fun t => u == t.natAbs
  let pts := (xs.map fun x => (x,(z:Int))) ++ (xs.map fun x => (x,-(z:Int)))
  have nz : (z:Int) ≠ 0 := fun e => nz (e ▸ hz)
  have nx : xs.Nodup := nt.sublist List.filter_sublist
  have np : pts.Nodup := by
    rw [List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨nx.imp ?_,nx.imp ?_,?_⟩
    · intro x y ne he
      exact ne (congrArg Prod.fst he)
    · intro x y ne he
      exact ne (congrArg Prod.fst he)
    · intro a ha b hb he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      have h : (z:Int) = -(z:Int) := congrArg Prod.snd he
      omega
  have pos (q : Int × Int) (hq : q ∈ pts) :
      q.1 ∈ T ∧ q.1.natAbs = u ∧ q.2 ∈ Z ∧ q.2.natAbs = z := by
    rcases List.mem_append.mp hq with h|h <;>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h <;>
      obtain ⟨ht,e⟩ := List.mem_filter.mp hx
    · exact ⟨ht,(beq_iff_eq.mp e).symm,hz,by simp⟩
    · exact ⟨ht,(beq_iff_eq.mp e).symm,sz _ hz,by simp⟩
  let tag := fun q : Int × Int =>
    if q.2-q.1 ∈ D then (false,q.2-q.1) else (true,q.2+q.1)
  have nt : (pts.map tag).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply np.imp_of_mem
    intro a b ha hb ne eq
    obtain ⟨at',ax,az,ay⟩ := pos _ ha
    obtain ⟨_,bx,_,by'⟩ := pos _ hb
    have := pt _ at'
    have := pz _ az
    apply ne
    apply same_point (ax.trans bx.symm) (ay.trans by'.symm) (by omega)
    unfold tag at eq
    split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq
    · exact .inl eq.2
    · cases eq.1
    · cases eq.1
    · exact .inr eq.2
  let ds := D.filter fun d => useful u z d.natAbs
  let ss := S.filter fun s => useful u z s.natAbs
  have sub : pts.map tag ⊆ ds.map (Prod.mk false) ++ ss.map (Prod.mk true) := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨ht,ex,hy,ey⟩ := pos _ hq
    unfold tag
    split
    · rename_i hd
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨hd,hits ex ey (.inl rfl)⟩,rfl⟩))
    · rename_i hd
      have hs := (cov _ ht _ hy).resolve_left hd
      exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨hs,hits ex ey (.inr rfl)⟩,rfl⟩))
  have h := size_subset nt sub
  simp only [pts,List.length_map,List.length_append] at h
  rw [Nat.two_mul]
  exact h

private theorem split_sum (f : Nat × Nat × Nat → Nat → Bool)
    (t : Nat × Nat × Nat) (ws : List (Nat × Nat × Nat)) (X : List Int) :
    (X.map fun x => ((t::ws).map fun a => if f a x.natAbs then a.2.2 else 0).sum).sum =
      (X.filter fun x => f t x.natAbs).length * t.2.2 +
      (X.map fun x => (ws.map fun a => if f a x.natAbs then a.2.2 else 0).sum).sum := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    split <;> simp only [List.length_cons,Nat.succ_mul] <;> omega

private theorem step_wght (t : Nat × Nat × Nat) (ws : List (Nat × Nat × Nat)) (X : List Int) :
    (X.map fun x => wght (t::ws) x.natAbs).sum =
      (X.filter fun x => t.1 == x.natAbs).length * t.2.2 +
      (X.map fun x => wght ws x.natAbs).sum :=
  split_sum (fun a n => a.1 == n) t ws X

private theorem step_B (t : Nat × Nat × Nat) (ws : List (Nat × Nat × Nat)) (X : List Int) :
    (X.map fun x => B (t::ws) x.natAbs).sum =
      (X.filter fun x => useful t.1 t.2.1 x.natAbs).length * t.2.2 +
      (X.map fun x => B ws x.natAbs).sum :=
  split_sum (fun a n => useful a.1 a.2.1 n) t ws X

private theorem charged (nt : T.Nodup) (sz : Symmetric Z) (nz : 0 ∉ Z)
    {p : Int} (pt : ∀ x ∈ T, x%2=1-p) (pz : ∀ z ∈ Z, z%2=p) (cov : ZI.Cover T Z D S)
    (ws : List (Nat × Nat × Nat)) (ok : ∀ t ∈ ws, (t.2.1:Int) ∈ Z) :
    2 * (T.map fun t => wght ws t.natAbs).sum ≤
      (D.map fun d => B ws d.natAbs).sum + (S.map fun s => B ws s.natAbs).sum := by
  induction ws with
  | nil =>
    have h (l : List Int) : (l.map fun _ => (0:Nat)).sum = 0 := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simp [wght,B,h]
  | cons t ws ih =>
    have sub := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have h := Nat.mul_le_mul_right t.2.2
      (rectangle_count nt sz nz pt pz cov t.1 t.2.1 (ok _ List.mem_cons_self))
    rw [Nat.add_mul,Nat.mul_assoc] at h
    rw [step_wght,step_B,step_B]
    omega

theorem Tableau.weighted {qs : List Cell} {i j m : Nat} {a q h A : Int}
    (d : Tableau qs i j a q h A m) (ws : List (Nat × Nat × Nat))
    (ok : ∀ t ∈ ws, t.2.1 ∈ radii A.toNat) :
    2 * ((Rb qs j q).map fun r => wght ws r.natAbs).sum ≤
      ((Db qs i j a q).map fun l => B ws l.natAbs).sum +
      ((Sb qs i j a q).map fun l => B ws l.natAbs).sum := by
  have cov : ZI.Cover (X qs i a) (Rb qs j q) (Db qs i j a q) (Sb qs i j a q) :=
    translate_grid (subgrid_colour (vacancy_grid d.b.dom) i (1-j)) _ _
  have h := charged (T:=Rb qs j q) (shifted_nd _ _ _) d.b.ax.sym d.b.ax.nz
    d.parity (fun x hx => (d.b.xb x hx).2.2) (Double.transpose_cover cov) ws
    (fun t ht => d.square.symm.subset (mem_signs.mpr ⟨_,ok _ ht,.inl rfl⟩))
  simpa only [List.map_map,Function.comp_def,Int.natAbs_neg] using h

end Queen75.Third
