import Queen75.DoubleRadiiGrid
import Queen75.DoubleEnergy

/-!
# Axis widths and ordered absolute-coordinate inequalities

All vacant coordinates on one axis lie in a common translated interval
of width 74. A maximum absolute coordinate can be taken positive for
this count, since the candidate list contains both signs.
-/
namespace Queen75.Double
open Queen75.Radii

variable {qs : List Cell} {i j : Nat} {a b : Int}

theorem Board.width (_d : Board qs i j a b) :
    (∀ x ∈ T qs i a, ∀ y ∈ T qs i a, x-y ≤ 74) ∧
    (∀ x ∈ R qs j b, ∀ y ∈ R qs j b, x-y ≤ 74) := by
  constructor <;> intro x hx y hy <;>
    have := Imbalance.shifted_range hx <;>
    have := Imbalance.shifted_range hy <;> omega

theorem narrow {T R : List Int} {M : Nat} {us : List Nat}
    (w : ∀ x ∈ T, ∀ y ∈ T, x-y ≤ 74) (nt : T.Nodup) (lt : 17 ≤ T.length)
    (mx : Top T R M) (st : T ⊆ signs us) :
    17 ≤ ((signs us).filter (fun t => (M:Int) - t ≤ 74)).length := by
  obtain ⟨x,hx,e⟩ := mx.1
  by_cases pos : 0 ≤ x
  · apply Nat.le_trans lt
    apply size_subset nt
    intro t ht
    have := w x hx t ht
    exact List.mem_filter.mpr ⟨st ht,decide_eq_true (by omega)⟩
  · have nn : (T.map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      apply nt.imp
      intro u v ne
      change -u ≠ -v
      omega
    have len : 17 ≤ (T.map Neg.neg).length := by rw [List.length_map]; exact lt
    apply Nat.le_trans len
    apply size_subset nn
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have := w u hu x hx
    refine List.mem_filter.mpr ⟨Nineteen.signs_abs.mpr ?_,decide_eq_true (by omega)⟩
    rw [Int.natAbs_neg]
    exact Nineteen.signs_abs.mp (st hu)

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

private theorem order_info {x y : Int} {l r : Nat} {zs : List Nat}
    (f : Nat → Int) (hx : x.natAbs ≤ 55) (hy : y.natAbs ≤ 55)
    (nx : x.natAbs ∉ zs) (ny : y.natAbs ∉ zs)
    (h : (l = x.natAbs ∧ r = y.natAbs) ∨ (l = y.natAbs ∧ r = x.natAbs)) :
    l ≤ 55 ∧ r ≤ 55 ∧ l ∉ zs ∧ r ∉ zs ∧ f x.natAbs + f y.natAbs = f l + f r ∧
      (x%2 ≠ y%2 → l%2 ≠ r%2) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hx,hy,nx,ny,rfl,by omega⟩
  · exact ⟨hy,hx,ny,nx,Int.add_comm _ _,by omega⟩

theorem Board.dual_abs (d : Board qs i j a b) {zs ks : List Nat}
    (pz : (Z qs i a).Perm (signs zs)) (pk : (K qs i j a b).Perm (0 :: signs ks))
    (f u v : Nat → Int) (F : Int) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    (hf : ∀ x : Nat, x ≤ 55 → ∀ y : Nat, y ≤ 55 → x ≤ y → x ∉ zs → y ∉ zs →
      y-x ∈ 0::ks → y+x ∈ 0::ks → u (y-x) + u (y+x) ≤ f x + f y)
    (hs : ∀ x : Nat, x ≤ 55 → ∀ y : Nat, y ≤ 55 → x ≤ y → x ∉ zs → y ∉ zs →
      x%2 ≠ y%2 → v (y-x) + v (y+x) ≤ f x + f y) :
    2 * tot u (K qs i j a b) + tot v (D qs i j a b) + tot v (S qs i j a b) +
    tot f (T qs i a) + tot f (R qs j b) + 2 * tot f (Z qs i a) ≤
    2 * tot f universe55 + (((T qs i a).length + (R qs j b).length - 34 : Nat) : Int) * F := by
  apply d.dual f u v F bounds
  · intro q hq
    obtain ⟨hx,hy,nx,ny,hd,hp⟩ := d.first_marginal pz pk hq
    obtain ⟨l,r,le,xy,diags⟩ := ordered (Spacing.shift (37+a) q.1) (Spacing.shift (37+b) q.2)
    obtain ⟨hl,hr,nl,nr,e,_⟩ := order_info f hx hy nx ny xy
    unfold charge
    rw [e]
    rcases diags with ⟨ed,ep⟩|⟨ed,ep⟩ <;> rw [ed,ep] <;> rw [ed] at hd <;> rw [ep] at hp
    · exact hf l hl r hr le nl nr hd hp
    · rw [Int.add_comm (u (r+l))]
      exact hf l hl r hr le nl nr hp hd
  · intro q hq
    obtain ⟨hx,hy,nx,ny,hp⟩ := d.second_marginal pz hq
    obtain ⟨l,r,le,xy,diags⟩ := ordered (Spacing.shift (37+a) q.1) (Spacing.shift (37+b) q.2)
    obtain ⟨hl,hr,nl,nr,e,par⟩ := order_info f hx hy nx ny xy
    have := hs l hl r hr le nl nr (par hp)
    unfold charge
    rcases diags with ⟨ed,ep⟩|⟨ed,ep⟩ <;> rw [ed,ep,e] <;> omega

end Queen75.Double
