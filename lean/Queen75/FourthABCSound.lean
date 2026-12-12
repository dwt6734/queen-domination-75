import Queen75.FourthABCDual

/-! A sparse price bound at the two extreme vacant coordinates. -/
namespace Queen75.FourthLP.Exceptional
open Queen75.Large Queen75.Four Queen75.Imbalance
open Trial (reward)
open Queen75.Double (tot tot_perm tot_append universe55 wght B)

private theorem floor (c : Trial) (h : Int) (xs : List Int) :
    (xs.length:Int) * h ≤ tot c.f xs + (c.reward xs:Int) + tot (c.deficit h) xs := by
  induction xs with
  | nil => simp [tot,reward]
  | cons x xs ih =>
    have b : h - c.f x.natAbs - (wght c.ws x.natAbs:Int) ≤ c.deficit h x.natAbs := by
      unfold Double.Cert.deficit; omega
    simp only [tot,reward,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      Int.natCast_add,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem pay {xs : List Int} {a : Nat} (c : Trial) (h : Int) (cap : (c.F:Int) ≤ h)
    (r : Range a xs) :
    18*h - tot (c.deficit h) xs + ((xs.length-18:Nat):Int)*c.F ≤
      tot c.f xs + (c.reward xs:Int) := by
  have b := floor c h xs

  rcases r.len with e|e <;> rw [e] at b ⊢ <;> simp only [Nat.reduceSub,Int.natCast_zero,
    Int.natCast_one,Int.zero_mul,Int.one_mul] <;> omega

private theorem bill {t r : List Int} {a : Nat} (c : Trial)
    (ht : (c.F:Int) ≤ c.ht) (hr : (c.F:Int) ≤ c.hr) (rt : Range a t) (rr : Range a r)
    :
    18*(c.ht+c.hr) - tot (c.deficit c.ht) t - tot (c.deficit c.hr) r +
      ((t.length+r.length-36:Nat):Int)*c.F ≤
      tot c.f t + tot c.f r + (c.reward t:Int) + (c.reward r:Int) := by
  have := rt.len
  have := rr.len
  rw [show t.length+r.length-36 = (t.length-18)+(r.length-18) by omega,
    Int.natCast_add,Int.add_mul]
  have := pay c _ ht rt
  have := pay c _ hr rr
  omega

private theorem vtot (c : Trial) (ds : List Int) :
    tot c.v ds = ((ds.map fun l => B c.ws l.natAbs).sum : Nat) - (ds.length:Int) * c.cost := by
  induction ds with
  | nil => simp [tot]
  | cons d ds ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.natCast_add,Int.add_mul,Int.one_mul,Double.Cert.v] at ih ⊢
    omega




private theorem opposite_cover {qs : List Cell} {i j : Nat} (p q : Int)
    (c : GridCovered (cols qs i) (rows qs j) (Spacing.colour qs 0)) :
    ZI.Cover (sub (axis (cols qs i)) p) (sub (axis (rows qs j)) q)
      (diffZero qs p q) (sumZero qs p q) := by
  apply translate_cover
  apply axis_cover
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := c x hx y hy
  rcases h with h|h
  · exact .inl (List.mem_map.mpr ⟨z,hz,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨z,hz,by omega⟩)

private theorem single {a : Nat} {t y d s : List Int} {b : Int}
    (r : Range a t) (ha : a ∈ bandEnds) (c : Trial)
    (py : (Z a).Perm (b :: y)) (cov : ZI.Cover t y d s)
    (ok : ∀ i ∈ c.ws, (i.2.1:Int) ∈ Z a) :
    2*c.reward t ≤ (d.map fun x => B c.ws x.natAbs).sum +
      (s.map fun x => B c.ws x.natAbs).sum + 2*lost c.ws b.natAbs := by
  have s : ∀ a ∈ bandEnds, 0 ∉ Z a ∧ ∀ z ∈ Z a, z%2=0 ∧ -z ∈ Z a := by decide +kernel
  have m := s _ ha
  refine charged r.nd (fun x hx => (m.2 _ hx).2) m.1 (p:=0)
    (fun x hx => (r.bound _ hx).1) (fun x hx => (m.2 _ hx).1) ?_ c.ws ok
  intro x hx z hz
  rcases List.mem_cons.mp (py.subset hz) with e|e
  · exact .inl e
  · exact .inr (cov _ hx _ e)

theorem exclude_base {qs : List Cell} {i j A : Nat} {p q : Int} {m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (eq : n.natAbs = m.natAbs)
    (c : Trial) (ck : valid c A = true)
    (t : Range A (sub (axis (cols qs j)) p))
    (r : Range A (sub (axis (rows qs i)) q))
    {x y : Int} (tx : Top (sub (axis (cols qs j)) p) x)
    (ty : Top (sub (axis (rows qs i)) q) y)
    (z : Kcost c A m x y ≤ da c x y e + da c x y f + sa c x y g + sa c x y h) : False := by
  have d := dual sel ok len p q pi qj A hA mx my pd ps c ck
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at ck
  obtain ⟨⟨⟨ht,hr⟩,pos⟩,_⟩ := ck
  have a := bill c ht hr t r
  have dz := penalty_bound t r tx ty (Large.all_cover p q sel.otherCovered) pd ps
    (c.deficit c.ht) (c.deficit c.hr)
    (by intro w; unfold Double.Cert.deficit; omega) (by intro w; unfold Double.Cert.deficit; omega)
  unfold da sa Kcost at z
  have bt := single t hA c my (opposite_cover p q sel.sameRows) pos
  have br := single r hA c mx (Large.transpose (opposite_cover p q sel.sameColumns)) pos
  simp only [List.map_map,Function.comp_def,Int.natAbs_neg] at br
  have dl : (diffZero qs p q).length=19 := by simp [diffZero,sub,(colour_sizes sel).1]
  have sl : (sumZero qs p q).length=19 := by simp [sumZero,sub,(colour_sizes sel).1]
  have xl : (sub (axis (cols qs j)) p).length = vc qs j := by simp [sub,axis]; rfl
  have yl : (sub (axis (rows qs i)) q).length = vr qs i := by simp [sub,axis]; rfl
  rw [xl,yl] at a
  rw [vtot,vtot,dl,sl,eq] at d
  rw [eq] at bt
  omega

theorem exclude {qs : List Cell} {i j A : Nat} {p q : Int} {m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (sp : Outer.Special (A:Int) m n [e,f] [g,h])
    (labs : ∀ z ∈ [e,f,g,h], z%4=2 ∧ z.natAbs ≤ 2*(76-A))
    (eq : n.natAbs = m.natAbs)
    (c : Trial) (ck : valid c A = true)
    (t : Range A (sub (axis (cols qs j)) p))
    (r : Range A (sub (axis (rows qs i)) q))
    {x y : Int} (tx : Top (sub (axis (cols qs j)) p) x)
    (ty : Top (sub (axis (rows qs i)) q) y)
    (gk : gain c A m n x y = true) : False := by
  exact exclude_base sel ok len pi qj hA mx my pd ps eq c ck t r tx ty
    (gain_ok hA sp labs c x y gk)

end Queen75.FourthLP.Exceptional

