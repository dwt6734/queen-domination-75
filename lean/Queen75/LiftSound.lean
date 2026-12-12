import Queen75.LiftPair
import Queen75.LiftTest
import Queen75.IntRing

/-!
# Soundness of the two energy tests

The centre displacement is odd. Each candidate column radius has to
serve every row except the omitted one on both translated rectangles.
Dropping the identity of the omission gives the first, cheaper bound.
-/
namespace Queen75.Lift
open Queen75.Radii
open Queen75.Even (sq)
variable {W : List Int} {zs : List Nat} {h k d : Int} {hs js : List Int}

private theorem both_signs {w : Int} (c : ∀ z ∈ signs zs, z ≠ k →
    z+d-w ∈ hs ∨ z+d+w ∈ hs) :
    ∀ z ∈ signs zs, z ≠ k → z+d-w.natAbs ∈ hs ∨ z+d+w.natAbs ∈ hs := by
  intro z hz ne
  have h := c z hz ne
  rcases Int.natAbs_eq w with e|e
  · simpa only [← e] using h
  · rw [show z+d-w.natAbs = z+d+w by omega,show z+d+w.natAbs = z+d-w by omega]
    exact h.symm

private theorem pools (a : Duo W zs h k hs js d) (w : Int) (hw : w ∈ W) :
    (w.natAbs ∈ rough zs hs d ∧ w.natAbs ∈ tight zs hs d k) ∧
    (w.natAbs ∈ rough zs js (-d) ∧ w.natAbs ∈ tight zs js (-d) h) := by
  have := a.bw _ hw
  have := a.pw _ hw
  have b : w.natAbs ≤ 37 := by omega
  have p : w.natAbs%2 = 1 := by omega
  have bd := a.bd
  exact ⟨mem_masks a.bd a.bz a.bh b p (both_signs (a.wh _ hw)),
    mem_masks (by omega) a.bz a.bj b p (both_signs (a.wj _ hw))⟩

private theorem fits {x : Nat} {xs ys : List Nat} (a : x ∈ xs) (b : x ∈ ys) :
    x ∈ common xs ys := List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr b⟩

private theorem nn (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega

private theorem coarse (a : Duo W zs h k hs js d) :
    70300 ≤ 3*sq (signs zs) + sq W + sq hs + sq js + 20*d*d + d*(js.sum-hs.sum) := by
  have ide : 2*((20*d*d + d*(js.sum-hs.sum)) -
       (-h*h-k*k+19*d*d+d*((js.sum-k)-(hs.sum-h)))) =
        (d-h)*(d-h)+(d+k)*(d+k)+h*h+k*k := by int_ring
  have := nn (d-h)
  have := nn (d+k)
  have := nn h
  have := nn k
  have e := a.energy
  rw [Int.neg_mul] at ide
  omega

private theorem no_wide (a : Duo W zs h k hs js d) : wide zs d h k ≠ true := by
  intro eq
  obtain ⟨z,hz,e⟩ := List.any_eq_true.mp eq
  obtain ⟨nk,f⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨y,hy,g⟩ := List.any_eq_true.mp f
  obtain ⟨nh,r⟩ := Bool.and_eq_true_iff.mp g
  have := a.width z hz (by simpa using nk) y hy (by simpa using nh)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at r
  omega

private theorem no_precise (a : Duo W zs h k hs js d) : precise zs hs js d h k ≠ true := by
  intro e
  let r := common (tight zs hs d k) (tight zs js (-d) h)
  have sub : ∀ w ∈ W, w.natAbs ∈ r :=
    fun w hw => fits (pools a w hw).1.2 (pools a w hw).2.2
  obtain ⟨c,v⟩ := mass_bound a.nw a.lw sub
  have u := a.energy
  unfold precise at e
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with (e|e)|e
  · exact Nat.not_lt.mpr c e
  · change 3*sq (signs zs) + mass r + sq hs + sq js - h*h - k*k +
      19*d*d + d*((js.sum-k)-(hs.sum-h)) < 70300 at e
    omega
  · exact no_wide a e

private theorem no_pair (a : Duo W zs h k hs js d) {is ks : List Int}
    (hi : h ∈ is) (hk : k ∈ ks) :
    verifyPair zs d (hs,is) (js,ks) ≠ true := by
  intro e
  let r := common (rough zs hs d) (rough zs js (-d))
  have sub : ∀ w ∈ W, w.natAbs ∈ r :=
    fun w hw => fits (pools a w hw).1.1 (pools a w hw).2.1
  obtain ⟨c,v⟩ := mass_bound a.nw a.lw sub
  have u := coarse a
  unfold verifyPair at e
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with (e|e)|e
  · exact Nat.not_lt.mpr c e
  · change 3*sq (signs zs) + mass r + sq hs + sq js + 20*d*d + d*(js.sum-hs.sum) < 70300 at e
    omega
  · exact no_precise a (List.all_eq_true.mp (List.all_eq_true.mp e _ hi) _ hk)

theorem Duo.reject (a : Duo W zs h k hs js d) {ps : List Part} {is ks : List Int}
    (mi : (hs,is) ∈ ps) (mk : (js,ks) ∈ ps) (hi : h ∈ is) (hk : k ∈ ks)
    (v : auditPair (zs,ps) = true) : False := by
  have md : d ∈ displacements := by
    have := a.bd
    have := a.odd
    exact List.mem_map.mpr ⟨(d+73).toNat/2,List.mem_range.mpr (by omega),by omega⟩
  have mn := (mass_bound a.nw a.lw (fun _ hw => (pools a _ hw).1.1)).1
  have res := List.all_eq_true.mp (List.all_eq_true.mp v d md) _ mi
  rcases Bool.or_eq_true_iff.mp res with lt|all
  · exact Nat.not_lt.mpr mn (of_decide_eq_true lt)
  · exact no_pair a hi hk (List.all_eq_true.mp all _ mk)

end Queen75.Lift
