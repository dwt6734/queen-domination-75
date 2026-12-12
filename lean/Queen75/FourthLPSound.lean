import Queen75.FourthLPCharge
import Queen75.FourthLPDual
import Queen75.FourthLPSupport

/-!
# Soundness of the common-list certificates

The two normalized axis lists may exchange roles. The auxiliary
weights depend only on the absolute value, which allows either sign
on the second normalized axis.
-/
namespace Queen75.FourthLP
open Queen75.Large Queen75.Four Queen75.Imbalance
open Queen75.Double (tot tot_perm tot_append universe55 wght B)

private theorem pay_full (f : Nat → Int) (hf : ∀ x, 0 ≤ f x)
    {xs us : List Int} (nd : xs.Nodup) (sub : xs ⊆ us) : tot f xs ≤ tot f us := by
  obtain ⟨r,p⟩ := Even.extraction _ _ nd sub
  have h (l : List Int) : 0 ≤ tot f l := by
    induction l with
    | nil => exact Int.le_refl _
    | cons x xs ih => exact Int.add_nonneg (hf _) ih
  rw [tot_perm _ p,tot_append]
  have := h r
  omega

private theorem pay_missing (f : Nat → Int) (hf : ∀ x, 0 ≤ f x)
    {xs us : List Int} (nd : xs.Nodup) (sub : xs ⊆ us ∨ xs.map Neg.neg ⊆ us) :
    tot f xs ≤ tot f us := by
  rcases sub with h|h
  · exact pay_full f hf nd h
  · have nn : (xs.map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact nd.imp (by intro x y h; change -x ≠ -y; omega)
    simpa only [tot,List.map_map,Function.comp_def,Int.natAbs_neg] using pay_full f hf nn h

namespace Trial
def reward (c : Trial) (rs : List Int) : Nat := (rs.map fun r => wght c.ws r.natAbs).sum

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

private theorem pay {xs us : List Int} {a : Nat} (c : Trial) (h : Int) (cap : (c.F:Int) ≤ h)
    (r : Range a xs) (sub : xs ⊆ us ∨ xs.map Neg.neg ⊆ us) :
    18*h - tot (c.deficit h) us + ((xs.length-18:Nat):Int)*c.F ≤
      tot c.f xs + (c.reward xs:Int) := by
  have b := c.floor h xs
  have u := pay_missing (c.deficit h) (by intro x; unfold Double.Cert.deficit; omega) r.nd sub
  rcases r.len with e|e <;> rw [e] at b ⊢ <;> simp only [Nat.reduceSub,Int.natCast_zero,
    Int.natCast_one,Int.zero_mul,Int.one_mul] <;> omega

private theorem bill {t r : List Int} {a : Nat} (c : Trial)
    (ht : (c.F:Int) ≤ c.ht) (hr : (c.F:Int) ≤ c.hr) (rt : Range a t) (rr : Range a r)
    (sub : (t ⊆ c.xs ∧ (r ⊆ c.ys ∨ r.map Neg.neg ⊆ c.ys)) ∨
      (r ⊆ c.xs ∧ (t ⊆ c.ys ∨ t.map Neg.neg ⊆ c.ys))) :
    18*(c.ht+c.hr) - tot (c.deficit c.ht) c.xs - tot (c.deficit c.hr) c.ys +
      ((t.length+r.length-36:Nat):Int)*c.F ≤
      tot c.f t + tot c.f r + (c.reward t:Int) + (c.reward r:Int) := by
  have := rt.len
  have := rr.len
  rw [show t.length+r.length-36 = (t.length-18)+(r.length-18) by omega,
    Int.natCast_add,Int.add_mul]
  rcases sub with ⟨u,v⟩|⟨u,v⟩
  · have := c.pay _ ht rt (.inl u)
    have := c.pay _ hr rr v
    omega
  · have := c.pay _ ht rr (.inl u)
    have := c.pay _ hr rt v
    omega

private theorem vtot (c : Trial) (ds : List Int) :
    tot c.v ds = ((ds.map fun l => B c.ws l.natAbs).sum : Nat) - (ds.length:Int) * c.cost := by
  induction ds with
  | nil => simp [tot]
  | cons d ds ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.natCast_add,Int.add_mul,Int.one_mul,Double.Cert.v] at ih ⊢
    omega


end Trial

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

theorem exclude {qs : List Cell} {i j A : Nat} {p q : Int} {m n e f g h : Int}
    (sel : SelectedGrid qs i j) (ok : Legal 75 qs) (len : qs.length=38)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q))
    (pd : (diffAll qs p q).Perm (kernelLabels ++ [e,f]))
    (ps : (sumAll qs p q).Perm (kernelLabels ++ [g,h]))
    (ge : g.natAbs=e.natAbs) (hf : h.natAbs=f.natAbs)
    (c : Trial) (ck : c.check A e.natAbs f.natAbs = true)
    (t : Range A (sub (axis (cols qs j)) p))
    (r : Range A (sub (axis (rows qs i)) q))
    (subsets : let xs := sub (axis (cols qs j)) p
               let ys := sub (axis (rows qs i)) q
               (xs ⊆ c.xs ∧ (ys ⊆ c.ys ∨ ys.map Neg.neg ⊆ c.ys)) ∨
               (ys ⊆ c.xs ∧ (xs ⊆ c.ys ∨ xs.map Neg.neg ⊆ c.ys))) : False := by
  have d := dual sel ok len p q pi qj A hA mx my pd ps ge hf c ck
  simp only [Trial.check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq,Trial.gain] at ck
  obtain ⟨⟨⟨⟨⟨ht,hr⟩,miss⟩,pos⟩,gain⟩,_⟩ := ck
  have tm := miss _ (mx.symm.subset List.mem_cons_self)
  have tn := miss _ (my.symm.subset List.mem_cons_self)
  have a := c.bill ht hr t r subsets
  have bt := single t hA c my (opposite_cover p q sel.sameRows) pos
  have br := single r hA c mx (Large.transpose (opposite_cover p q sel.sameColumns)) pos
  simp only [List.map_map,Function.comp_def,Int.natAbs_neg] at br
  have dl : (diffZero qs p q).length=19 := by simp [diffZero,sub,(colour_sizes sel).1]
  have sl : (sumZero qs p q).length=19 := by simp [sumZero,sub,(colour_sizes sel).1]
  have xl : (sub (axis (cols qs j)) p).length = vc qs j := by simp [sub,axis]; rfl
  have yl : (sub (axis (rows qs i)) q).length = vr qs i := by simp [sub,axis]; rfl
  rw [xl,yl] at a
  rw [c.vtot,c.vtot,dl,sl] at d
  omega

end Queen75.FourthLP
