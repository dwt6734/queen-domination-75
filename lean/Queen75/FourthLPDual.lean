import Queen75.FourthLPCert
import Queen75.FourthChart

/-!
# Coordinate and diagonal charges in the 19 by 19 branches

As in the twenty-point case we charge the two labels of each queen
to its two coordinates. The displaced axes each have one missing
point of the common progression. We retain their charges separately
so they can be combined with the losses on the opposite rectangles.
-/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four
open Queen75.Double (tot tot_append tot_perm tot_bounds universe55 charge)

def diffZero (qs : List Cell) (p q : Int) :=
  sub ((Spacing.colour qs 0).map fun c => (c.2:Int)-c.1) (q-p)

def sumZero (qs : List Cell) (p q : Int) :=
  sub ((Spacing.colour qs 0).map fun c => (c.2:Int)+c.1) (q+p)

private def coords (ts : List Nat) (p : Int) := sub (axis ts) p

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
  unfold coords sub axis
  rw [← List.map_append,← List.map_append]
  exact (p.map _).map _

private theorem coords_nd {xs : List Nat} (nd : xs.Nodup) (a : Int) :
    (coords xs a).Nodup := by
  exact sub_nd (axis_nd nd) _

private theorem whole_bound (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    {a : Int} (ha : 19 ≤ a ∧ a ≤ 55) :
    tot f (coords (List.range 75) a) ≤ tot f universe55 := by
  have s : coords (List.range 75) a ⊆ universe55 := by
    intro z hz
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp hz)
    change (u:Int) = z+a at e
    have := List.mem_range.mp hu
    exact List.mem_map.mpr ⟨(z+55).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨r,pr⟩ := Even.extraction _ _ (coords_nd List.nodup_range a) s
  rw [tot_perm f pr,tot_append]
  have := (tot_bounds f F bounds r).1
  omega

/-- Counting repeated occurrences also works if a coordinate is used more
than twice. The number of repeats is the small vacancy count minus 18. -/
private theorem axis_bound (f : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    {ts : List Nat} (len : ts.length=38) {i j : Nat} (ij : i+j=1)
    (li : (Spacing.linesOf ts i).length=19) {a : Int} (ha : 19 ≤ a ∧ a ≤ 55) :
    tot f (coords ts a) + tot f (coords (Spacing.linesOf ts i) a) +
      tot f (coords (Spacing.linesOf ts j) a) ≤
      tot f universe55 + (((Spacing.linesOf ts j).length - 18 : Nat) : Int) * F := by
  let os := (List.range 75).filter ts.contains
  have nd : os.Nodup := List.nodup_range.sublist List.filter_sublist
  have s : coords os a ⊆ coords ts a := by
    intro z hz
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp hz)
    exact mem_sub.mpr (List.mem_map.mpr ⟨u,List.contains_iff_mem.mp (List.mem_filter.mp hu).2,e⟩)
  obtain ⟨r,pr⟩ := Even.extraction _ _ (coords_nd nd a) s
  have wh : (os ++ vacant 75 ts).Perm (List.range 75) := List.filter_append_perm ts.contains _
  have sp : (Spacing.linesOf ts i ++ Spacing.linesOf ts j).Perm (vacant 75 ts) :=
    parity_parts id _ _ _ (by omega) (by omega) (by omega)
  have lr : r.length = (Spacing.linesOf ts j).length - 18 := by
    have l1 := pr.length_eq
    have l2 := wh.length_eq
    have l3 := sp.length_eq
    simp only [List.length_append,coords,sub,axis,List.length_map,List.length_range] at l1 l2 l3 ⊢
    omega
  have h := (tot_bounds f F bounds r).2
  rw [lr] at h
  have := whole_bound f F bounds ha
  have := coord_split f sp a
  have := coord_split f wh a
  rw [tot_perm f pr,tot_append]
  omega

/-- Sign and coordinate changes may interchange the two label
magnitudes. The charged total is invariant under both operations. -/
private theorem ordered (x y : Int) :
    ∃ l r : Nat, l ≤ r ∧
      ((l = x.natAbs ∧ r = y.natAbs) ∨ (l = y.natAbs ∧ r = x.natAbs)) ∧
      (((y-x).natAbs = r-l ∧ (y+x).natAbs = r+l) ∨
       ((y-x).natAbs = r+l ∧ (y+x).natAbs = r-l)) := by
  by_cases h : x.natAbs ≤ y.natAbs
  · exact ⟨x.natAbs,y.natAbs,h,.inl ⟨rfl,rfl⟩,by omega⟩
  · exact ⟨y.natAbs,x.natAbs,by omega,.inr ⟨rfl,rfl⟩,by omega⟩


theorem centre {A : Nat} (hA : A ∈ bandEnds) {m p : Int} {ts : List Nat} {i : Nat}
    (mx : (Z A).Perm (m :: sub (axis (Spacing.linesOf ts i)) p)) :
    (A:Int)-2 ≤ p ∧ p ≤ 76-(A:Int) := by
  have small (z : Int) (hz : z ∈ Z A) : z=m ∨ (0 ≤ z+p ∧ z+p ≤ 74) := by
    rcases List.mem_cons.mp (mx.subset hz) with e|h
    · exact .inl e
    obtain ⟨u,hu,f⟩ := List.mem_map.mp (mem_sub.mp h)
    have := (vacant_mem.mp (List.mem_filter.mp hu).1).1
    change (u:Int) = z+p at f
    omega
  have all : ∀ a ∈ bandEnds, (a:Int) ∈ Z a ∧ -(a:Int) ∈ Z a ∧
      (a:Int)-2 ∈ Z a ∧ -((a:Int)-2) ∈ Z a := by decide +kernel
  obtain ⟨a,b,c,d⟩ := all A hA
  have := small _ a
  have := small _ b
  have := small _ c
  have := small _ d
  omega

private theorem colour_charge (f u : Nat → Int) {gs : List Cell} {p q : Int}
    (hf : ∀ z ∈ gs, charge f u ((z.1:Int)-p) ((z.2:Int)-q)) :
    tot u (sub (gs.map fun z => (z.2:Int)-z.1) (q-p)) +
      tot u (sub (gs.map fun z => (z.2:Int)+z.1) (q+p)) ≤
      tot f (coords (gs.map Prod.fst) p) + tot f (coords (gs.map Prod.snd) q) := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons z gs ih =>
    have e := hf z List.mem_cons_self
    have h := ih (fun w hw => hf w (List.mem_cons_of_mem _ hw))
    unfold charge at e
    rw [show (z.2:Int)-q-(z.1-p) = (z.2:Int)-z.1-(q-p) by omega,
        show (z.2:Int)-q+(z.1-p) = (z.2:Int)+z.1-(q+p) by omega] at e
    simp only [tot,coords,sub,axis,List.map_cons,List.sum_cons] at h ⊢
    omega

private theorem Trial.pays {c : Trial} {A k t : Nat} (ck : c.check A k t = true)
    {x y : Int} (hx : x.natAbs ≤ 76-A) (hy : y.natAbs ≤ 76-A) :
    (legal k t (y-x).natAbs → legal k t (y+x).natAbs → charge c.f c.u x y) ∧
      (x%2 ≠ y%2 → charge c.f c.v x y) := by
  obtain ⟨_,hxy⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨hv,ok⟩ := Bool.and_eq_true_iff.mp hxy
  obtain ⟨l,r,lr,xy,dg⟩ := ordered x y
  have eq : c.f x.natAbs + c.f y.natAbs = c.f l + c.f r := by
    rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have par : x%2 ≠ y%2 → l%2 ≠ r%2 := by omega
  have v1 := of_decide_eq_true (List.all_eq_true.mp hv (r-l) (List.mem_range.mpr (by omega)))
  have v2 := of_decide_eq_true (List.all_eq_true.mp hv (r+l) (List.mem_range.mpr (by omega)))
  have hc := List.all_eq_true.mp ok r (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hc l (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff] at hc
  constructor
  · intro d s
    unfold charge
    rcases dg with ⟨ed,es⟩|⟨ed,es⟩ <;>
      rw [ed] at d <;> rw [es] at s <;> rw [ed,es] <;>
      have := hc.2.resolve_left (by simp [d,s]) <;> omega
  · intro h
    have := hc.1.resolve_left (par h)
    unfold charge
    rcases dg with ⟨ed,es⟩|⟨ed,es⟩ <;> rw [ed,es] <;> omega

private theorem legal_pair {u v z : Int} (hz : z ∈ kernelLabels ++ [u,v]) :
    legal u.natAbs v.natAbs z.natAbs = true := by
  rcases List.mem_append.mp hz with m|m
  · have h : ∀ t ∈ kernelLabels, t.natAbs%2=0 ∧ t.natAbs ≤ 16 := by decide +kernel
    simp [legal,(h z m).1,(h z m).2]
  · simp at m
    rcases m with rfl|rfl <;> simp [legal]

private theorem two_tot (c : Nat → Int) (x y : Int) :
    tot c (kernelLabels ++ [x,y]) = tot c kernelLabels + c x.natAbs + c y.natAbs := by
  rw [tot_append]
  simp [tot,Int.add_assoc]

private theorem miss_tot (c : Nat → Int) {xs ys : List Int} {x : Int} (p : xs.Perm (x::ys)) :
    tot c xs = c x.natAbs + tot c ys := by rw [tot_perm c p]; rfl

theorem dual {qs : List Cell} {i j : Nat} {m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (p q : Int) (pi : p%2=i) (qj : q%2=j) (A : Nat) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (ge : g.natAbs=e.natAbs) (hf : h.natAbs=f.natAbs)
    (c : Trial) (ck : c.check A e.natAbs f.natAbs = true) :
    2*(tot c.u kernelLabels + c.u e.natAbs + c.u f.natAbs) +
      tot c.v (diffZero qs p q) + tot c.v (sumZero qs p q) +
      tot c.f (sub (axis (cols qs j)) p) + tot c.f (sub (axis (rows qs i)) q) +
      2*tot c.f (Z A) ≤ 2*tot c.f universe55 + ((vc qs j + vr qs i - 36 : Nat) : Int)*c.F +
      c.f m.natAbs + c.f n.natAbs := by
  have ij := sel.opposite
  have cl := centre hA mx
  have rw := centre hA my
  have lo : 24 ≤ A := by simp [bandEnds] at hA; omega
  have inside (z : Cell) (hz : z ∈ qs) :
      ((z.1:Int)-p).natAbs ≤ 76-A ∧ ((z.2:Int)-q).natAbs ≤ 76-A := by
    obtain ⟨u,v⟩ := ok.2 _ hz
    omega
  have red : tot c.u (diffAll qs p q) + tot c.u (sumAll qs p q) ≤
      tot c.f (coords ((Spacing.colour qs 1).map Prod.fst) p) +
      tot c.f (coords ((Spacing.colour qs 1).map Prod.snd) q) := by
    apply colour_charge
    intro z hz
    obtain ⟨bx,by'⟩ := inside z (List.mem_filter.mp hz).1
    apply (Trial.pays ck bx by').1
    · apply legal_pair
      apply pd.subset
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,by omega⟩
    · rw [← ge,← hf]
      apply legal_pair
      apply ps.subset
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,by omega⟩
  have blue : tot c.v (diffZero qs p q) + tot c.v (sumZero qs p q) ≤
      tot c.f (coords ((Spacing.colour qs 0).map Prod.fst) p) +
      tot c.f (coords ((Spacing.colour qs 0).map Prod.snd) q) := by
    apply colour_charge
    intro z hz
    obtain ⟨bx,by'⟩ := inside z (List.mem_filter.mp hz).1
    have par : (z.1+z.2)%2=0 := beq_iff_eq.mp (List.mem_filter.mp hz).2
    exact (Trial.pays ck bx by').2 (by omega)
  rw [tot_perm c.u pd,tot_perm c.u ps,two_tot,two_tot,ge,hf] at red
  have groups : (Spacing.colour qs 0 ++ Spacing.colour qs 1).Perm qs :=
    parity_parts squareSum qs 0 1 (by decide) (by decide) (by decide)
  have axes (w : Cell → Nat) (t : Int) :
      tot c.f (coords ((Spacing.colour qs 0).map w) t) +
        tot c.f (coords ((Spacing.colour qs 1).map w) t) = tot c.f (coords (qs.map w) t) := by
    apply coord_split
    rw [← List.map_append]
    exact groups.map w
  have x := axes Prod.fst p
  have y := axes Prod.snd q
  have cx := axis_bound c.f c.F c.bounds (ts:=qs.map Prod.fst) (by rw [List.length_map,len])
    ij sel.columns (a:=p) (by omega)
  have cy := axis_bound c.f c.F c.bounds (ts:=qs.map Prod.snd) (by rw [List.length_map,len])
    (i:=j) (j:=i) (by omega) sel.rows (a:=q) (by omega)
  have eq : (((vc qs j + vr qs i - 36 : Nat) : Int) * c.F) =
      (((vc qs j - 18 : Nat) : Int) * c.F) + (((vr qs i - 18 : Nat) : Int) * c.F) := by
    rw [← Int.add_mul]
    congr 1
    rcases sel.profile with t|t|t <;> omega
  rw [eq]
  have zx := miss_tot c.f mx
  have zy := miss_tot c.f my
  change tot c.f (coords (qs.map Prod.fst) p) + tot c.f (sub (axis (cols qs i)) p) +
    tot c.f (sub (axis (cols qs j)) p) ≤ tot c.f universe55 + ((vc qs j - 18 : Nat) : Int) * c.F at cx
  change tot c.f (coords (qs.map Prod.snd) q) + tot c.f (sub (axis (rows qs j)) q) +
    tot c.f (sub (axis (rows qs i)) q) ≤ tot c.f universe55 + ((vr qs i - 18 : Nat) : Int) * c.F at cy
  omega

end Queen75.FourthLP
