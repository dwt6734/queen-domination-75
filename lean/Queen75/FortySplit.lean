import Queen75.ExSplit
import Queen75.FortyReflection

namespace Queen75.Forty
open Queen75.Imbalance Queen75.ZI

structure Split (Z R H : List Int) (z r : Int) : Prop where
  nz : Z.Nodup
  nr : R.Nodup
  nh : H.Nodup
  lz : Z.length=20
  lr : R.length=19
  lh : H.length=19
  sym : Symmetric Z
  ev : ∀ x ∈ Z, x%2=0
  pr : ∀ x ∈ R, x%2=1
  ph : ∀ x ∈ H, x%2=1
  parityZ : z%2=0
  parityR : r%2=1
  bigZ : (part4 Z z).length=10
  smallZ : (part4 Z (z+2)).length=10
  bigR : (part4 R r).length=10
  smallR : (part4 R (r+2)).length=9
  labels : (part4 H (r-z)).length=9
  other : (part4 H (r-z+2)).length=10
  big : Cover (part4 Z z) (part4 R r) (part4 H (r-z)) (part4 H (r-z))
  small : Cover (part4 Z (z+2)) (part4 R (r+2)) (part4 H (r-z)) (part4 H (r-z))
  cover : Cover Z R H H

/-- For nineteen labels, the central coefficient is nonzero for every
allocation between the two directions. A 10 by 11 rectangle is impossible. -/
private theorem central {d s : Nat} (h : d+s=19) :
    Unpaired.coeff d s 9 ≠ 0 := by
  have c : (List.range 20).all (fun i =>
      decide (Unpaired.coeff i (19-i) 9 ≠ 0)) = true := by decide +kernel
  rw [show s=19-d by omega]
  exact of_decide_eq_true (List.all_eq_true.mp c d (List.mem_range.mpr (by omega)))

private theorem ten_bound {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (l : xs.length=10) (n : ds.length+ss.length=19) (c : Cover xs ys ds ss) :
    ys.length ≤ 10 := by
  by_cases h : ys.length ≤ 10
  · exact h
  have bound := Spacing.two_directions nx ny (by omega) (by omega) c
  have t := test_top xs ys ds ss 0 0 9 (by omega) (by omega)
  rw [test_zero c] at t
  have wtxy := Int.mul_ne_zero (wt_ne nx (by omega)) (wt_ne ny (by omega))
  exact (Int.mul_ne_zero wtxy (central n) t.symm).elim

private theorem ten_odd {W : List Int} (nw : W.Nodup) (lw : W.length=20)
    (sw : Symmetric W) (pw : ∀ x ∈ W, x%2=1) :
    (part4 W 1).length=10 := by
  have f (i k : Int) (e : (-i)%4=k%4) : (part4 W i).length ≤ (part4 W k).length := by
    have n : ((part4 W i).map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (part4_nd nw i).imp (by intro x y ne; change -x ≠ -y; omega)
    have s : (part4 W i).map Neg.neg ⊆ part4 W k := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm,hp⟩ := part4_mem.mp hy
      exact part4_mem.mpr ⟨sw _ hm,by omega⟩
    simpa only [List.length_map] using size_subset n s
  have a := f 1 3 (by decide)
  have b := f 3 1 (by decide)
  have e := part4_total 1 pw
  rw [show (1:Int)+2=3 by decide] at e
  omega

theorem cross_bound {W R I : List Int} (nw : W.Nodup) (nr : R.Nodup)
    (lw : W.length=20) (li : I.length=19) (sw : Symmetric W)
    (pw : ∀ x ∈ W, x%2=1) {k : Int} (pi : ∀ x ∈ I, x%2=k%2)
    (cw : Cover W R I I) (j : Int) (hj : (j-1)%2=k%2) :
    (part4 R j).length ≤ 10 := by
  have p := part4_total (j-1) (fun x hx => (pi x hx).trans hj.symm)
  rw [show j-1+2=j+1 by omega,li] at p
  exact ten_bound (part4_nd nw 1) (part4_nd nr j)
    (ten_odd nw lw sw pw) p (part4_cover cw 1 j)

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

/-- Orient the two column residues so that the larger row class and
the chosen column class are served by nine common labels. -/
theorem split_four {Z W R H I : List Int} (nz : Z.Nodup) (nw : W.Nodup)
    (nr : R.Nodup) (nh : H.Nodup) (lz : Z.length=20) (lw : W.length=20)
    (lr : R.length=19) (lh : H.length=19) (li : I.length=19)
    (sz : Symmetric Z) (sw : Symmetric W)
    (pz : ∀ x ∈ Z, x%2=0) (pw : ∀ x ∈ W, x%2=1)
    (pr : ∀ x ∈ R, x%2=1) (ph : ∀ x ∈ H, x%2=1)
    (pi : ∀ x ∈ I, x%2=0) (bz : ∀ x ∈ Z, -36 ≤ x ∧ x ≤ 36)
    (cz : Cover Z R H H) (cw : Cover W R I I) : ∃ z r : Int, Split Z R H z r := by
  have ub (i : Int) (hi : i%2=1) : (part4 R i).length ≤ 10 :=
    cross_bound nw nr lw li sw pw (k:=0) pi cw i (by omega)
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

end Queen75.Forty
