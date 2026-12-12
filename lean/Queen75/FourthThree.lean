import Queen75.FourthDegrees

/-!
# Spacing three cannot occur on the board

The nine signed labels on both completed squares are multiples
of three. The degree bounds force eight further multiples in each
direction. The resulting score 34 contradicts the board bound 33.
-/
namespace Queen75.Large
open Queen75.Four Queen75.ZI Paired
open Queen75.Radii (signs)
open Queen75.Spacing (score nr res)

variable {qs : List Cell} {i j a b : Nat} {p q : Int} {ws vs : List Nat}

private theorem split_nr (l : List Int) (r s p : Int)
    (rs : s%4=(r+2)%4) (par : ∀ x ∈ l, x%2 = r%2) :
    nr 0 (sub l p) = nr 0 (sub (pick l r) p) + nr 0 (sub (pick l s) p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have pe := par x List.mem_cons_self
    have h := ih (fun y hy => par y (List.mem_cons_of_mem _ hy))
    simp only [nr,res,sub,Four.pick,List.filter_cons,List.map_cons,beq_iff_eq] at h ⊢
    have e : x%4=r%4 ∧ x%4≠s%4 ∨ x%4≠r%4 ∧ x%4=s%4 := by omega
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · simp only [if_pos a,if_neg b,List.map_cons,List.filter_cons,beq_iff_eq]
      split <;> (try simp only [List.length_cons]) <;> omega
    · simp only [if_neg a,if_pos b,List.map_cons,List.filter_cons,beq_iff_eq]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem score_split (sel : SelectedGrid qs i j) (sp : Split qs i j a b) (p q : Int) :
    score qs 1 p q =
      nr 0 (sub (D qs a b) (q-p)) + nr 0 (sub (F qs a b) (q-p)) +
      (nr 0 (sub (S qs a b) (q+p)) + nr 0 (sub (G qs a b) (q+p))) := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  let cs := Spacing.colour qs 1
  have dp := split_nr (cs.map fun c => (c.2:Int)-c.1)
    ((b:Int)-a) ((↑(b+2 : Nat):Int)-a) (q-p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have ap := split_nr (cs.map fun c => (c.2:Int)+c.1)
    ((b:Int)+a) ((↑(b+2 : Nat):Int)+a) (q+p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have d : Spacing.D (cs.map (Spacing.move p q)) =
      sub (cs.map fun c => (c.2:Int)-c.1) (q-p) := by
    simp only [Spacing.D,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  have s : Spacing.S (cs.map (Spacing.move p q)) =
      sub (cs.map fun c => (c.2:Int)+c.1) (q+p) := by
    simp only [Spacing.S,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  change nr 0 (Spacing.D (cs.map (Spacing.move p q))) +
    nr 0 (Spacing.S (cs.map (Spacing.move p q))) = _
  rw [d,s,dp,ap]
  rfl

private theorem nr_nine {l : List Int} (p : l.Perm (0 :: signs [12,24,36,48])) : nr 0 l = 9 :=
  (p.filter (fun z => z%3 == 0)).length_eq.trans (by decide)

theorem Nine.partial (sel : SelectedGrid qs i j) (a b : Nat) (p q : Int)
    (pw : (sub (R qs i a) p).Perm (signs ws)) (pu : (sub (U qs j b) q).Perm (signs ws))
    (mx : Missing (sub (X qs i a) p) (signs vs)) (my : Missing (sub (Y qs j b) q) (signs vs)) :
    ∃ g h, Partial (signs ws) (signs vs) (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) g h := by
  obtain ⟨g,pg⟩ := mx
  obtain ⟨h,ph⟩ := my
  refine ⟨g,h,?_,?_⟩
  · intro x hx y hy
    rcases List.mem_cons.mp (ph.subset hy) with e|m
    · exact .inl e
    · exact .inr (mixed_cover sel a b p q x (pw.symm.subset hx) y m)
  · intro x hx y hy
    rcases List.mem_cons.mp (pg.subset hx) with e|m
    · exact .inl e
    have c : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) b)
      obtain ⟨_,_,e₁,e₂⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact .inr (.inr (translate_cover c p q x m y (pu.symm.subset hy)))

theorem Ten.partial (sel : SelectedGrid qs i j) (sp : Split qs i j a b) (p q : Int)
    (pw : (sub (R qs i a) p).Perm (signs ws)) (pu : (sub (U qs j b) q).Perm (signs vs))
    (mx : Missing (sub (X qs i a) p) (signs vs)) (my : Missing (sub (Y qs j b) q) (signs ws)) :
    ∃ g h, Partial (signs ws) (signs vs) (sub (D qs a b) (q-p)) (sub (S qs a b) (q+p)) g h := by
  obtain ⟨g,pg⟩ := mx
  obtain ⟨h,ph⟩ := my
  refine ⟨g,h,?_,?_⟩
  · intro x hx y hy
    exact .inr (translate_cover (axis_cover sp.covered) p q x (pw.symm.subset hx) y (pu.symm.subset hy))
  · intro x hx y hy
    rcases List.mem_cons.mp (pg.subset hx) with e|m
    · exact .inl e
    rcases List.mem_cons.mp (ph.subset hy) with e|n
    · exact .inr (.inl e)
    have c : Cover (X qs i a) (Y qs j b) (D qs a b) (S qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) (b+2))
      obtain ⟨e₁,e₂,_,_⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact .inr (.inr (translate_cover c p q x m y n))

theorem Ten.main_size (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    (sub (D qs a b) (q-p)).length = 10 ∧ (sub (S qs a b) (q+p)).length = 10 := by
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    (colour_sizes sel).2 (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

theorem Ten.dense (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.dense ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs vs) ∧
      (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs ws) := by
  obtain ⟨ws,vs,ks,row,r,u,l,mx,my⟩ := h.remaining sel sp
  rcases alternatives row with ⟨t,rfl⟩|⟨rfl,sparse⟩
  · exact ⟨ws,vs,t,r,u,l,mx,my⟩
  obtain ⟨g,n,c⟩ := Ten.partial sel sp p q r u mx my
  obtain ⟨dl,sl⟩ := h.main_size sel sp
  have := c.concentration sparse dl sl
  have := nr_nine l
  have := nr_nine (h.data.agree.symm.trans l)
  rw [score_split sel sp p q] at cap
  omega

theorem Nine.dense (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.dense ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs ws) ∧
      (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs vs) := by
  obtain ⟨ws,vs,ks,row,r,u,l,mx,my⟩ := h.remaining sel sp
  rcases alternatives row with ⟨t,rfl⟩|⟨rfl,sparse⟩
  · exact ⟨ws,vs,t,r,u,l,mx,my⟩
  obtain ⟨g,n,c⟩ := Nine.partial sel a b p q r u mx my
  obtain ⟨dl,sl⟩ := h.mixed_size sel sp
  have := c.concentration sparse dl sl
  have := nr_nine l
  have := nr_nine (h.data.agree.symm.trans l)
  rw [score_split sel sp p q] at cap
  omega

end Queen75.Large

