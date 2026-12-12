import Queen75.ThirdEvenEnergy
import Queen75.ThirdEvenCharge

/-!
# Soundness of the band certificates

The seventeen prescribed common labels contribute their exact weight.
The other two must have magnitude 18 or 2A−18. Each coordinate
deficit is nonnegative, so paying it on an entire candidate list is
valid even when some positions on that list are occupied.
-/
namespace Queen75.Third
open Queen75.Radii Queen75.Imbalance
open Queen75.Double (tot tot_perm tot_append universe55 wght B)

variable {qs : List Cell} {i j m : Nat} {a q h A : Int}

private theorem Tableau.base_bound (d : Tableau qs i j a q h A m) (c : Trial) :
    c.base A.toNat ≤ tot c.u (Hb qs i j a q) := by
  obtain ⟨sub,nd,len,mem⟩ := d.hb
  obtain ⟨xs,p⟩ := Even.extraction _ _ (by decide : core.Nodup) sub
  have l := p.length_eq
  rw [List.length_append,len,show core.length=17 by decide] at l
  obtain ⟨nd1,nd2,dis⟩ := List.pairwise_append.mp (p.nodup nd)
  have pay (x : Int) (hx : x ∈ xs) :
      min (c.u 18) (c.u (2*A.toNat-18)) ≤ c.u x.natAbs := by
    have ne : x ∉ core := fun k => dis _ k _ hx rfl
    obtain ⟨par,f⟩ := mem x (p.symm.subset (List.mem_append.mpr (.inr hx)))
    have := d.radius
    unfold InFrame at f
    simp [core,signs] at ne
    rcases show x.natAbs = 18 ∨ x.natAbs = 2*A.toNat-18 by omega with e|e <;>
      rw [e] <;> omega
  have more : (xs.length:Int) * min (c.u 18) (c.u (2*A.toNat-18)) ≤ tot c.u xs := by
    clear p dis l nd2
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      have := ih (fun z hz => pay z (List.mem_cons_of_mem _ hz))
      have := pay x List.mem_cons_self
      simp only [tot,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
        List.map_cons,List.sum_cons] at *
      omega
  rw [show xs.length=2 by omega] at more
  rw [tot_perm _ p,tot_append,Trial.base]
  omega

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

namespace Trial

def reward (c : Trial) (rs : List Int) : Nat := (rs.map fun r => wght c.ws r.natAbs).sum

private theorem col_floor (c : Trial) (xs : List Int) :
    (xs.length:Int) * c.ht ≤ tot c.f xs + tot c.dt xs := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have h : c.ht - c.f x.natAbs ≤ c.dt x.natAbs := by unfold dt; omega
    simp only [tot,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem row_floor (c : Trial) (xs : List Int) :
    (xs.length:Int) * c.hr ≤ tot c.f xs + 2*(c.reward xs:Int) + tot c.dr xs := by
  induction xs with
  | nil => simp [tot,reward]
  | cons x xs ih =>
    have h : c.hr - c.f x.natAbs - 2*(wght c.ws x.natAbs:Int) ≤ c.dr x.natAbs := by
      unfold dr; omega
    simp only [tot,reward,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      Int.natCast_add,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem cols (c : Trial) (d : Tableau qs i j a q h A m) (sub : T qs i a ⊆ c.xs)
    (hf : c.ht ≤ (c.F:Int)) :
    18*c.ht - tot c.dt c.xs - (c.F:Int) +
      (((T qs i a).length - 17 : Nat) : Int) * c.F ≤ tot c.f (T qs i a) := by
  have h1 := c.col_floor (T qs i a)
  have h2 := pay_full (xs:=T qs i a) c.dt (by intro x; unfold dt; omega) (shifted_nd _ _ _) sub
  rcases d.b.tl with e|e <;> rw [e] at h1 ⊢ <;> simp only [Nat.reduceSub,Int.natCast_zero,
    Int.natCast_one,Int.zero_mul,Int.one_mul] <;> omega

private theorem rows (c : Trial) (d : Tableau qs i j a q h A m) (sub : Rb qs j q ⊆ c.ys) :
    18*c.hr - tot c.dr c.ys ≤ tot c.f (Rb qs j q) + 2*(c.reward (Rb qs j q):Int) := by
  have h1 := c.row_floor (Rb qs j q)
  have h2 := pay_full (xs:=Rb qs j q) c.dr (by intro x; unfold dr; omega) (shifted_nd _ _ _) sub
  rw [d.r_len] at h1
  omega

private theorem vtot (c : Trial) (ds : List Int) :
    tot c.v ds = ((ds.map fun l => B c.ws l.natAbs).sum : Nat) - (ds.length:Int) * c.cost := by
  induction ds with
  | nil => simp [tot]
  | cons d ds ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.natCast_add,Int.add_mul,Int.one_mul,Double.Cert.v] at ih ⊢
    omega

theorem excludes_general (c : Trial) (d : Tableau qs i j a q h A m) (ht : c.ht ≤ (c.F:Int))
    (miss : ∀ x ∈ radii A.toNat, c.f x ≤ c.miss)
    (hz : ∀ t ∈ c.ws, t.2.1 ∈ radii A.toNat)
    (gain : c.gain A.toNat = true) (xy : testBound c A.toNat m = true)
    (st : T qs i a ⊆ c.xs) (sr : Rb qs j q ⊆ c.ys) : False := by
  have gain := of_decide_eq_true gain
  have hm := miss _ (Nineteen.signs_abs.mp (d.square.subset (d.py.symm.subset List.mem_cons_self)))
  have dual := d.checked_dual c xy
  have wt := d.weighted c.ws hz
  change 2 * c.reward (Rb qs j q) ≤ _ at wt
  have hl : (Db qs i j a q).length = 19 := by
    simp only [Db,BoardReflection.diff,Spacing.D,List.length_map,d.b.second]
  have sl : (Sb qs i j a q).length = 19 := by
    simp only [Sb,BoardReflection.plus,Spacing.S,List.length_map,d.b.second]
  rw [tot_perm _ d.square,c.vtot,c.vtot,hl,sl] at dual
  have := d.base_bound c
  have := c.cols d st ht
  have := c.rows d sr
  omega

theorem excludes (c : Trial) (d : Band qs i j a q h A) (ok : c.check A.toNat = true)
    (st : T qs i a ⊆ c.xs) (sr : Rb qs j q ⊆ c.ys) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨ht,miss⟩,hz⟩,gain⟩,xy⟩ := ok
  exact c.excludes_general d.tableau ht miss hz gain xy st sr

end Trial
end Queen75.Third
