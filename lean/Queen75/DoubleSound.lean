import Queen75.DoubleCheck

/-!
# Soundness of the integral witnesses

The cost of a repeated row or column is bounded by F. A deficit
accounts for each sign which could be present on a small axis, paying
for all candidate positions, even those not actually vacant.
-/
namespace Queen75.Double
open Queen75.Radii
namespace Cert

def wsum (c : Cert) (xs : List Int) := (xs.map fun x => wght c.ws x.natAbs).sum

private theorem floor_sum (c : Cert) (h : Int) (xs : List Int) :
    (xs.length:Int) * h ≤ tot c.f xs + (c.wsum xs : Int) + tot (c.deficit h) xs := by
  induction xs with
  | nil => simp [tot,wsum]
  | cons x xs ih =>
    have hx : h - c.f x.natAbs - (wght c.ws x.natAbs : Int) ≤ c.deficit h x.natAbs := by
      unfold deficit; omega
    simp only [tot,wsum,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.natCast_add,Int.add_mul,Int.one_mul] at ih ⊢
    omega

private theorem def_nonneg (c : Cert) (h : Int) (xs : List Int) :
    0 ≤ tot (c.deficit h) xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    change 0 ≤ c.deficit h x.natAbs + tot (c.deficit h) xs
    apply Int.add_nonneg _ ih
    unfold deficit; omega

private theorem axis (c : Cert) (h : Int) (hh : (c.F:Int) ≤ h) {xs us : List Int}
    (nd : xs.Nodup) (l : 17 ≤ xs.length) (sub : xs ⊆ us) :
    17*h + ((xs.length:Int)-17) * (c.F:Int) - tot (c.deficit h) us ≤
    tot c.f xs + (c.wsum xs : Int) := by
  obtain ⟨r,pr⟩ := Even.extraction _ _ nd sub
  have h1 := c.floor_sum h xs
  have h2 := c.def_nonneg h r
  have h3 := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ (xs.length:Int)-17 by omega)
  rw [Int.sub_mul,Int.sub_mul] at h3
  rw [tot_perm _ pr,tot_append,Int.sub_mul]
  omega

private theorem vtot (c : Cert) (ds : List Int) :
    tot c.v ds = ((ds.map fun d => B c.ws d.natAbs).sum : Nat) - (ds.length:Int) * c.cost := by
  induction ds with
  | nil => simp [tot]
  | cons d ds ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.natCast_add,Int.add_mul,Int.one_mul,v] at ih ⊢
    omega

theorem excludes (c : Cert) {qs : List Cell} {i j : Nat} {a b : Int}
    (d : Board qs i j a b) {zs ks : List Nat}
    (pz : (Z qs i a).Perm (signs zs)) (pk : (K qs i j a b).Perm (0 :: signs ks))
    (ok : c.check zs ks = true)
    (sub : (T qs i a ⊆ c.xs ∧ R qs j b ⊆ c.ys) ∨
           (R qs j b ⊆ c.xs ∧ T qs i a ⊆ c.ys)) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,gain] at ok
  obtain ⟨⟨⟨⟨ht,hr⟩,hz⟩,gain⟩,xy⟩ := ok
  have dual := d.dual_abs pz pk c.f c.u c.v c.F c.bounds
    (fun x hx y hy h nx ny => (c.checked xy x hx y hy h nx ny).1)
    (fun x hx y hy h nx ny => (c.checked xy x hx y hy h nx ny).2)
  have g := d.grid
  rw [tot_perm _ pz,tot_perm _ pk,c.vtot,c.vtot,g.ld,g.ls] at dual
  have wt := g.weighted pz c.ws hz
  have l := g.lt
  have r := g.lr
  have e : (((T qs i a).length + (R qs j b).length - 34 : Nat) : Int) =
      ((T qs i a).length-17 : Int) + ((R qs j b).length-17 : Int) := by omega
  rw [e,Int.add_mul] at dual
  change c.wsum (T qs i a) + c.wsum (R qs j b) ≤ _ at wt
  rcases sub with ⟨st,sr⟩|⟨sr,st⟩
  · have ax := c.axis c.ht ht g.nt l st
    have ay := c.axis c.hr hr g.nr r sr
    omega
  · have ax := c.axis c.hr hr g.nt l st
    have ay := c.axis c.ht ht g.nr r sr
    omega

end Cert
end Queen75.Double
