import Queen75.FourthMatch

/-!
# The central case, counting small labels from the board

On the compact shapes, a matching-parity occupied line within 19 of
its centre can only have offset 2 or -2. In each axis these offsets
are available at most twice in total. At least five matching queens
therefore use a diagonal of magnitude at least 40. This contradicts
the 35 small entries required by the two diagonal bundles.
-/

namespace Queen75.Large.Central
open Queen75.Four Queen75.ZI Queen75.Imbalance

def near (z : Int) : Bool := decide (-39 ≤ z ∧ z ≤ 39)
def small (t : Nat) (p : Int) : Bool := decide (-19 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 19)
def inside (l : List Int) : Nat := (l.filter near).length
def close (ts : List Nat) (i : Nat) (p : Int) :=
  ((byParity id ts i).filter (fun t => small t p)).length

theorem close_bound {ts : List Nat} {i j a : Nat} {p : Int} {w : List Int}
    (nd : ts.Nodup ∨ OneRepeat ts j) (ij : i+j=1) (pi : (p-i)%2=0)
    (sy : Symmetric w) (short : pos w = radii 2 ∨ pos w = radii 6)
    (major : w ⊆ sub (axis (piece (Spacing.linesOf ts i) a)) p)
    (minor : labels ⊆ sub (axis (piece (Spacing.linesOf ts i) (a+2))) p) :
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
  have incl : (byParity id ts i).filter (fun t => small t p) ⊆
      [(p-2).toNat,(p+2).toNat] := by
    intro t ht
    obtain ⟨m,hp⟩ := List.mem_filter.mp ht
    obtain ⟨mt,et⟩ := List.mem_filter.mp m
    simp [small] at hp
    simp at et
    have ml : (t:Int)-p ∉ labels := fun h => occurs _ mt _ (minor h)
    have mw : (t:Int)-p ∉ w := fun h => occurs _ mt _ (major h)
    have mp : (t:Int)-p ∉ pos w := fun h => mw (mem_pos.mp h).1
    have mn : -((t:Int)-p) ∉ pos w :=
      fun h => mw (by simpa using sy _ (mem_pos.mp h).1)
    rcases short with h|h <;> rw [h] at mp mn <;>
      simp [labels,radii] at ml mp mn ⊢ <;> omega
  exact size_subset (nn.sublist List.filter_sublist) incl


theorem usage (gs : List Cell) (i j : Nat) (p q : Int) :
    (cellGroup gs i j).length +
      inside (sub (gs.map fun c => (c.2:Int)-c.1) (q-p)) +
      inside (sub (gs.map fun c => (c.2:Int)+c.1) (q+p)) ≤
    2*gs.length + close (gs.map Prod.fst) i p + close (gs.map Prod.snd) j q := by
  induction gs with
  | nil => simp [inside,close,byParity,cellGroup,sub]
  | cons c gs ih =>
    simp only [cellGroup,inside,close,byParity,sub,List.map_cons,List.filter_cons,
      id_eq,Bool.and_eq_true,beq_iff_eq,List.length_cons] at ih ⊢
    by_cases m : c.1%2=i ∧ c.2%2=j
    · simp only [m.1,m.2,and_self,↓reduceIte,List.filter_cons,List.length_cons]
      split <;> split <;> split <;> split <;>
        (try simp only [List.length_cons]) <;>
        simp only [near,small,decide_eq_true_eq] at * <;> omega
    · rw [if_neg m]
      have l (u : Nat) (xs : List Nat) (k : Nat) (b : Int) :
          (xs.filter (fun t => small t b)).length ≤
            ((if u%2=k then u::xs else xs).filter (fun t => small t b)).length := by
        split
        · rw [List.filter_cons]
          split <;> simp
        · exact Nat.le_refl _
      have := l c.1 ((gs.map Prod.fst).filter (fun t => t%2==i)) i p
      have := l c.2 ((gs.map Prod.snd).filter (fun t => t%2==j)) j q
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem split_inside (l : List Int) (r s p : Int)
    (rs : s%4=(r+2)%4) (par : ∀ x ∈ l, x%2 = r%2) :
    inside (sub l p) = inside (sub (pick l r) p) + inside (sub (pick l s) p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have pe := par x List.mem_cons_self
    have h := ih (fun y hy => par y (List.mem_cons_of_mem _ hy))
    simp only [inside,sub,pick,List.filter_cons,List.map_cons,beq_iff_eq] at h ⊢
    have e : x%4=r%4 ∧ x%4≠s%4 ∨ x%4≠r%4 ∧ x%4=s%4 := by omega
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · rw [if_pos a,if_neg b,List.map_cons,List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega
    · rw [if_neg a,if_pos b,List.map_cons,List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem mixed_lower {w f g : List Int} (nw : w.Nodup) (lw : w.length = 10)
    (sy : Symmetric w) (short : pos w = radii 2 ∨ pos w = radii 6)
    (mixed : Cover w labels f g) : 17 ≤ inside f + inside g := by
  have small_pos (x : Int) (m : x ∈ w) (p : 0 < x) : x ≤ 22 := by
    have := mem_pos.mpr ⟨m,p⟩
    rcases short with a|a <;> rw [a] at this <;> simp [radii] at this <;> omega
  have band (x : Int) (m : x ∈ w) : -22 ≤ x ∧ x ≤ 22 := by
    by_cases px : 0 < x
    · have := small_pos x m px; omega
    by_cases nx : x < 0
    · have := small_pos _ (sy _ m) (by omega); omega
    omega
  have small_cov : Cover w labels (f.filter near) (g.filter near) := by
    intro x hx y hy
    have := band x hx
    have b : -16 ≤ y ∧ y ≤ 16 := by simp [labels] at hy; omega
    rcases mixed _ hx _ hy with h|h
    · exact .inl (List.mem_filter.mpr ⟨h,by simp [near]; omega⟩)
    · exact .inr (List.mem_filter.mpr ⟨h,by simp [near]; omega⟩)
  have := Spacing.two_directions nw (show labels.Nodup by decide) (by omega)
    (by decide) small_cov
  rw [lw,show labels.length = 9 by rfl] at this
  unfold inside
  omega

theorem close_mono {xs ys : List Nat} (s : xs.Sublist ys) (i : Nat) (p : Int) :
    close xs i p ≤ close ys i p :=
  ((s.filter fun t => t%2 == i).filter fun t => small t p).length_le

theorem usage_upper {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (xl : close (qs.map Prod.fst) i p ≤ 2) (yl : close (qs.map Prod.snd) j q ≤ 2) :
    inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p)) +
      (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤ 33 := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have sg : (Spacing.colour qs 1).Sublist qs := List.filter_sublist
  have xl' := Nat.le_trans (close_mono (sg.map Prod.fst) i p) xl
  have yl' := Nat.le_trans (close_mono (sg.map Prod.snd) j q) yl
  have used := usage (Spacing.colour qs 1) i j p q
  have group := colour_group qs i j
  rw [show (i+j)%2=1 by omega] at group
  rw [group,sel.matching,(colour_sizes sel).2] at used
  have dp := split_inside ((Spacing.colour qs 1).map fun c => (c.2:Int)-c.1)
    ((b:Int)-a) ((↑(b+2 : Nat):Int)-a) (q-p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  have ap := split_inside ((Spacing.colour qs 1).map fun c => (c.2:Int)+c.1)
    ((b:Int)+a) ((↑(b+2 : Nat):Int)+a) (q+p) (by omega) (by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      have : (c.1+c.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      omega)
  rw [dp,ap] at used
  change 9 + (inside (sub (D qs a b) (q-p)) + inside (sub (F qs a b) (q-p))) +
    (inside (sub (S qs a b) (q+p)) + inside (sub (G qs a b) (q+p))) ≤
    2*19 + close ((Spacing.colour qs 1).map Prod.fst) i p +
      close ((Spacing.colour qs 1).map Prod.snd) j q at used
  omega

theorem impossible {qs : List Cell} {i j a b : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q)
    (xp : (sub (X qs i a) p).Perm labels) (yp : (sub (Y qs j b) q).Perm labels)
    (lp : (sub (D qs a b) (q-p)).Perm labels)
    (short : pos (sub (R qs i a) p) = radii 2 ∨ pos (sub (R qs i a) p) = radii 6)
    (mixed : Cover (sub (R qs i a) p) labels (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p))) :
    False := by
  have ij := sel.opposite
  have ai := sp.ax
  have bj := sp.by'
  have parity := h.parity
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
  have xl := close_bound (a := a) (p := p) nx ij (by omega) h.data.xSymm short
    (fun _ m => m) xp.symm.subset
  have yl := close_bound (i := j) (a := b) (p := q) ny (by omega) (by omega)
    h.data.xSymm short h.agree.subset yp.symm.subset
  have used := usage_upper sel sp xl yl
  have d : inside (sub (D qs a b) (q-p)) = 9 :=
    (lp.filter near).length_eq.trans (by decide)
  have s : inside (sub (S qs a b) (q+p)) = 9 :=
    ((h.data.agree.symm.trans lp).filter near).length_eq.trans (by decide)
  have m := mixed_lower (sub_nd h.data.xNodup _) (by simp [sub,h.data.xSize])
    h.data.xSymm short mixed
  omega

end Queen75.Large.Central
