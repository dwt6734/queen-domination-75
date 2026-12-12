import Queen75.FourthRemaining

/-!
# Endpoint restrictions from board occupancy

For endpoint 20 both vacancy axes contain the signed even progression
from 2 to 20 except for one entry each. This leaves at most two
nearby matching queen coordinates per axis, the centre and the missing
entry. Endpoint 38 requires a span of 74 even after a deletion, which
is impossible for the odd axis.
-/
namespace Queen75.Large.Paired
open Queen75.Four Queen75.ZI Queen75.Large.Central
open Queen75.Radii (signs)

def Compact (ws vs : List Nat) : Prop :=
  (ws = [2,6,10,14,18] ∧ vs = [4,8,12,16,20]) ∨
  (ws = [4,8,12,16,20] ∧ vs = [2,6,10,14,18])

theorem Compact.flip {ws vs : List Nat} (c : Compact ws vs) : Compact vs ws :=
  c.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

private theorem compact_mem {ws vs : List Nat} (c : Compact ws vs)
    (z : Int) (ez : z%2=0) (nz : z≠0) (bz : -19 ≤ z ∧ z ≤ 19) :
    z ∈ signs ws ∨ z ∈ signs vs := by
  have m : z ∈ signs [2,6,10,14,18] ∨ z ∈ signs [4,8,12,16,20] := by
    simp [signs]
    omega
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact m
  · exact m.symm

theorem compact_close {ts : List Nat} {i j a : Nat} {p : Int} {ws vs : List Nat}
    (nd : ts.Nodup ∨ OneRepeat ts j) (ij : i+j=1) (pi : (p-i)%2=0)
    (c : Compact ws vs)
    (major : (sub (axis (piece (Spacing.linesOf ts i) a)) p).Perm (signs ws))
    (minor : Missing (sub (axis (piece (Spacing.linesOf ts i) (a+2))) p) (signs vs)) :
    close ts i p ≤ 2 := by
  have nn : (byParity id ts i).Nodup := by
    rcases nd with h|⟨r,xs,hr,_,nx,e⟩
    · exact h.sublist List.filter_sublist
    · have he := e.filter (fun t => t%2 == i)
      rw [List.filter_cons_of_neg (by simp; omega)] at he
      exact he.symm.nodup (nx.sublist List.filter_sublist)
  have occurs (t : Nat) (ht : t ∈ ts) (r : Nat) :
      (t:Int)-p ∉ sub (axis (piece (Spacing.linesOf ts i) r)) p := by
    intro h
    rw [mem_sub,Int.sub_add_cancel] at h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    have bad := (vacant_mem.mp (List.mem_filter.mp (List.mem_filter.mp hz).1).1).2
    exact bad ((show t=z by omega) ▸ ht)
  obtain ⟨x,px⟩ := minor
  have incl : (byParity id ts i).filter (fun t => small t p) ⊆ [p.toNat,(p+x).toNat] := by
    intro t ht
    obtain ⟨m,hp⟩ := List.mem_filter.mp ht
    obtain ⟨mt,et⟩ := List.mem_filter.mp m
    simp [small] at hp
    simp at et
    by_cases z : (t:Int)-p=0
    · simp; omega
    rcases compact_mem c ((t:Int)-p) (by omega) z hp with w|v
    · exact (occurs _ mt _ (major.symm.subset w)).elim
    · have e := (List.mem_cons.mp (px.subset v)).resolve_right (occurs _ mt _)
      simp
      omega
  exact size_subset (nn.sublist List.filter_sublist) incl

private theorem large_bound {ts : List Nat} {i a : Nat} {p z : Int}
    (h : z ∈ sub (axis (piece (Spacing.linesOf ts i) a)) p) :
    0 ≤ z+p ∧ z+p ≤ 74 ∧ (z+p)%2=i := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp h)
  have v := (List.mem_filter.mp hu).1
  have := (vacant_mem.mp (List.mem_filter.mp v).1).1
  have := lines_parity _ _ _ v
  change (u:Int)=z+p at e
  omega

theorem odd_span {ts : List Nat} {i a : Nat} {p : Int} (odd : i=1)
    (major : (sub (axis (piece (Spacing.linesOf ts i) a)) p).Perm
      (signs [20,24,28,32,36]))
    (minor : Missing (sub (axis (piece (Spacing.linesOf ts i) (a+2))) p)
      (signs [22,26,30,34,38])) : False := by
  have a' := large_bound (major.symm.subset (show (36:Int) ∈ signs [20,24,28,32,36] by decide))
  have b' := large_bound (major.symm.subset (show (-36:Int) ∈ signs [20,24,28,32,36] by decide))
  obtain ⟨x,px⟩ := minor
  rcases List.mem_cons.mp (px.subset (show (38:Int) ∈ signs [22,26,30,34,38] by decide)) with e|e
  · have h := (List.mem_cons.mp (px.subset (show (-38:Int) ∈ signs [22,26,30,34,38] by decide))).resolve_left
      (by omega)
    have := large_bound h
    omega
  · have := large_bound e
    omega

private theorem far_labels {w v f g : List Int} {ws vs : List Nat}
    (nw : w.Nodup) (nv : v.Nodup) (lw : w.length=10) (lv : v.length=10)
    (c : Compact ws vs) (pw : w.Perm (signs ws)) (pv : v.Perm (signs vs))
    (mix : Mixed w v f g) : 17 ≤ inside f + inside g := by
  have bnd (x : Int) (hx : x ∈ w) (y : Int) (hy : y ∈ v) :
      near (y-x) = true ∧ near (y+x) = true := by
    have a : ∀ t ∈ signs [2,6,10,14,18], -18 ≤ t ∧ t ≤ 18 := by
      intro t ht; simp [signs] at ht; omega
    have b : ∀ t ∈ signs [4,8,12,16,20], -20 ≤ t ∧ t ≤ 20 := by
      intro t ht; simp [signs] at ht; omega
    simp [near]
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := a x (pw.subset hx)
      have := b y (pv.subset hy)
      omega
    · have := b x (pw.subset hx)
      have := a y (pv.subset hy)
      omega
  have tight {u : List Int} (sub : u ⊆ v) (nu : u.Nodup) (lu : 9 ≤ u.length)
      (c : Cover w u f g) : 17 ≤ inside f + inside g := by
    have narrow : Cover w u (f.filter near) (g.filter near) := by
      intro x hx y hy
      have bc := bnd x hx y (sub hy)
      rcases c x hx y hy with h|h
      · exact .inl (List.mem_filter.mpr ⟨h,bc.1⟩)
      · exact .inr (List.mem_filter.mpr ⟨h,bc.2⟩)
    have := Spacing.two_directions nw nu (by omega) (by omega) narrow
    unfold inside
    omega
  rcases mix with h|⟨_,_,n,hn,h,_⟩
  · exact tight (fun _ m => m) nv (by omega) h
  · exact tight List.erase_subset (nv.erase n) (by rw [List.length_erase_of_mem hn,lv]; decide) h

theorem compact_impossible {ws vs : List Nat} {w v l l' f g : List Int}
    (c : Compact ws vs) (mixed : Mixed w v f g)
    (pw : w.Perm (signs ws)) (pv : v.Perm (signs vs))
    (pl : l.Perm (0 :: signs [4,8,12,16])) (eq : l.Perm l')
    (upper : inside l + inside l' + (inside f + inside g) ≤ 33) : False := by
  have d : inside l = 9 := (pl.filter near).length_eq.trans (by decide)
  have s : inside l' = 9 := ((eq.symm.trans pl).filter near).length_eq.trans (by decide)
  have nd (a b : List Nat) (ha : Compact a b) : (signs a).Nodup ∧ (signs a).length = 10 := by
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have u := nd _ _ c
  have t := nd _ _ c.flip
  have b := far_labels (pw.symm.nodup u.1) (pv.symm.nodup t.1)
    (pw.length_eq.trans u.2) (pv.length_eq.trans t.2) c pw pv mixed
  omega

variable {qs : List Cell} {i j a b : Nat} {p q : Int} {ws vs : List Nat}

private theorem tight_usage {rs us xs ys : List Nat}
    (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (pi : (p-a)%4=0 ∨ (p-a)%4=2) (qj : (q-b)%4=0 ∨ (q-b)%4=2)
    (cx : Compact rs xs) (cy : Compact us ys)
    (pr : (sub (R qs i a) p).Perm (signs rs)) (pu : (sub (U qs j b) q).Perm (signs us))
    (mx : Missing (sub (X qs i a) p) (signs xs)) (my : Missing (sub (Y qs j b) q) (signs ys)) :
    inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p)) +
      (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤ 33 := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have nx : (qs.map Prod.fst).Nodup ∨ OneRepeat (qs.map Prod.fst) j := by
    rcases sel.profile with r|r|r
    · exact .inl r.2.2.1
    · exact .inr r.2.2.1
    · exact .inl r.2.2.1
  have ny : (qs.map Prod.snd).Nodup ∨ OneRepeat (qs.map Prod.snd) i := by
    rcases sel.profile with r|r|r
    · exact .inl r.2.2.2
    · exact .inl r.2.2.2
    · exact .inr r.2.2.2
  have xl := compact_close (a := a) (p := p) nx ij (by omega) cx pr mx
  have yl := compact_close (i := j) (a := b) (p := q) ny (by omega) (by omega) cy pu my
  exact usage_upper sel sp xl yl

theorem regular_nine (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q)
    (r : (sub (R qs i a) p).Perm (signs ws)) (u : (sub (U qs j b) q).Perm (signs ws))
    (l : (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (x : Missing (sub (X qs i a) p) (signs vs)) (y : Missing (sub (Y qs j b) q) (signs vs)) :
    ¬ Compact ws vs ∧ ¬(ws=[20,24,28,32,36] ∧ vs=[22,26,30,34,38]) := by
  constructor
  · intro c
    have := h.parity
    have upper := tight_usage sel sp (by omega) (by omega) c c r u x y
    exact compact_impossible c (h.mixed sel x y) r (.refl _) l h.data.agree (by omega)
  · rintro ⟨rfl,rfl⟩
    have := sel.opposite
    rcases (show i=1 ∨ j=1 by omega) with a|b
    · exact odd_span a r x
    · exact odd_span b u y

theorem regular_ten (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q)
    (r : (sub (R qs i a) p).Perm (signs ws)) (u : (sub (U qs j b) q).Perm (signs vs))
    (l : (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]))
    (x : Missing (sub (X qs i a) p) (signs vs)) (y : Missing (sub (Y qs j b) q) (signs ws)) :
    ¬ Compact ws vs ∧ ¬(ws=[20,24,28,32,36] ∧ vs=[22,26,30,34,38]) := by
  constructor
  · intro c
    have := h.parity
    have upper := tight_usage sel sp (by omega) (by omega) c c.flip r u x y
    exact compact_impossible c (h.mixed sel sp).1 r u l h.data.agree (by omega)
  · rintro ⟨_,rfl⟩
    have := symmetric_bound h.data.ySymm 38 (u.symm.subset (by decide))
    omega

end Queen75.Large.Paired
