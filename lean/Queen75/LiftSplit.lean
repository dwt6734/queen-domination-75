import Queen75.FortyLift

/-!
# Residue rectangles in II.9

The two classes of even columns are nonempty and have even sizes.
Against a fixed row residue their side sums give an upper bound
of eleven rows. At eleven equality would be necessary on both
rectangles, impossible by parity. No second column grid is needed.
-/
namespace Queen75.Lift
open Queen75.Imbalance Queen75.ZI

private theorem z_size {Z : List Int} (nz : Z.Nodup) (lz : Z.length=20)
    (sz : Symmetric Z) (pz : ∀ x ∈ Z, x%2=0) (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (i : Int) (hi : i%2=0) :
    0 < (part4 Z i).length ∧ (part4 Z i).length%2=0 := by
  have sym : Symmetric (part4 Z i) := by
    intro z hz
    obtain ⟨h,p⟩ := part4_mem.mp hz
    exact part4_mem.mpr ⟨sz _ h, by omega⟩
  have nn : 0 ∉ part4 Z i :=
    fun h => symmetric_no_zero nz sz (by omega) (part4_mem.mp h).1
  refine ⟨?_,symmetric_even (part4_nd nz i) sym nn⟩
  let pool := (List.range 19).map (fun n : Nat => 4*(n:Int)-36+(i+2)%4)
  have sub : part4 Z (i+2) ⊆ pool := by
    intro x hx
    obtain ⟨m,p⟩ := part4_mem.mp hx
    have := bz _ m
    exact List.mem_map.mpr ⟨((x+36)/4).toNat,List.mem_range.mpr (by omega),by omega⟩
  have := size_subset (part4_nd nz _) sub
  rw [show pool.length=19 by simp [pool]] at this
  have := part4_total i (fun x hx => (pz x hx).trans hi.symm)
  omega

private theorem product_class {Z R H : List Int} (cz : Cover Z R H H)
    (z r k : Int) (he : z%2=0) (hk : (r-z)%4=k%4) :
    Cover (part4 Z z) (part4 R r) (part4 H k) (part4 H k) := by
  have c := part4_cover cz z r
  rw [part4_eq H hk,part4_eq H (show (r+z)%4=k%4 by omega)] at c
  exact c

theorem split_four {Z R H : List Int} (nz : Z.Nodup) (nr : R.Nodup) (nh : H.Nodup)
    (lz : Z.length=20) (lr : R.length=19) (lh : H.length=19)
    (sz : Symmetric Z) (pz : ∀ x ∈ Z, x%2=0)
    (pr : ∀ x ∈ R, x%2=1) (ph : ∀ x ∈ H, x%2=1)
    (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (cz : Cover Z R H H) : ∃ z r : Int, Forty.Split Z R H z r := by
  have ub (i : Int) (hi : i%2=1) : (part4 R i).length ≤ 10 := by
    by_cases le : (part4 R i).length ≤ 10
    · exact le
    obtain ⟨p₀,e₀⟩ := z_size nz lz sz pz bz 0 rfl
    obtain ⟨p₂,e₂⟩ := z_size nz lz sz pz bz 2 rfl
    have c₀ := product_class cz 0 i i rfl (by omega)
    have c₂ := product_class cz 2 i (i+2) rfl (by omega)
    have b₀ := part4_bound (part4_nd nz _) (part4_nd nr _) c₀ p₀ (by omega)
    have b₂ := part4_bound (part4_nd nz _) (part4_nd nr _) c₂ p₂ (by omega)
    have z := part4_total 0 pz
    rw [Int.zero_add] at z
    have h := part4_total i (fun x hx => (ph x hx).trans hi.symm)
    omega
  obtain ⟨r,hr,br,sr⟩ : ∃ r : Int, r%2=1 ∧ (part4 R r).length=10 ∧
      (part4 R (r+2)).length=9 := by
    have s := part4_total 1 pr
    have b := ub 1 rfl
    have c := ub (1+2) rfl
    by_cases h : (part4 R 1).length=10
    · exact ⟨1,rfl,h,by omega⟩
    · refine ⟨1+2,rfl,by omega,?_⟩
      rw [part4_eq R (show ((1:Int)+2+2)%4=1%4 by decide)]
      omega
  obtain ⟨z,hz,ls⟩ : ∃ z : Int, z%2=0 ∧ (part4 H (r-z)).length ≤ 9 := by
    have := part4_total r (fun x hx => (ph x hx).trans hr.symm)
    by_cases h : (part4 H r).length ≤ 9
    · exact ⟨0,rfl,by simpa using h⟩
    · refine ⟨2,rfl,?_⟩
      rw [part4_eq H (show (r-2)%4=(r+2)%4 by omega)]
      omega
  have b := product_class cz z r (r-z) hz rfl
  have s := product_class cz (z+2) (r+2) (r-z) (by omega) (by omega)
  obtain ⟨zp,ze⟩ := z_size nz lz sz pz bz z hz
  obtain ⟨wp,we⟩ := z_size nz lz sz pz bz (z+2) (by omega)
  have tb := part4_bound (part4_nd nz _) (part4_nd nr _) b zp (by omega)
  have ts := part4_bound (part4_nd nz _) (part4_nd nr _) s wp (by omega)
  have zu := part4_total z (fun x hx => (pz x hx).trans hz.symm)
  have hu := part4_total (r-z) (fun x hx => (ph x hx).trans (by omega))
  exact ⟨z,r,nz,nr,nh,lz,lr,lh,sz,pz,pr,ph,hz,hr,by omega,by omega,
    br,sr,by omega,by omega,b,s,cz⟩

end Queen75.Lift
