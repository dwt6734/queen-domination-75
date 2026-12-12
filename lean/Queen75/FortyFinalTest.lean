import Queen75.FortyFinalDefs
import Queen75.FortyMatching
import Queen75.FullAccounting

/-!
# Soundness of the final arithmetic test in Part II.8

The two second moments fix the square of u. The remaining sum fixes
the odd integer q after at most two deletions. The energy inequality
then leaves only the patterns treated by the matching certificates.
-/
namespace Queen75.Forty
open Queen75.Radii
open Queen75.Even (sq perm_sum extraction)
namespace Final

private theorem norm_eq (zs : List Nat) : sq (signs zs) = norm zs := by
  have e := (Full.perm_moments (List.Perm.refl
    (zs.map Int.ofNat ++ zs.map (fun x : Nat => -(x:Int))))).2
  rw [signs,← e]
  clear e
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [sq,norm,List.map_cons,List.sum_cons,Int.neg_mul,Int.mul_neg,Int.neg_neg,
      Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul,Int.mul_add] at ih ⊢
    omega

private theorem sq_mono {x y : Nat} (h : x*x ≤ y*y) : x ≤ y := by
  by_cases lt : y < x
  · have a := Nat.mul_le_mul_left y (Nat.le_of_lt lt)
    have b := Nat.mul_lt_mul_of_pos_right lt (show 0<x by omega)
    omega
  · omega

/-- A perfect square in the search interval yields its exact root. -/
private theorem exact_root (m k lo : Nat) (hl : lo ≤ m) (hu : m < lo+2^k) :
    root (m*m) k lo = m := by
  induction k generalizing lo with
  | zero =>
    rw [root]
    rw [Nat.pow_zero] at hu
    omega
  | succ k ih =>
    rw [root]
    rw [Nat.pow_succ] at hu

    split
    · rename_i e
      exact ih _ (sq_mono e) (by omega)
    · rename_i e
      apply ih _ hl
      exact Nat.lt_of_not_ge (fun he => e (Nat.mul_le_mul he he))

/-- The recursion can delete exactly the occurrences outside T,
including the case of repeated entries in the input list. -/
private theorem drop_ok {check : List Int → Int → Bool} {T us extras : List Int}
    (perm : us.Perm (extras ++ T))
    (ok : dropRows check extras.length us us.sum = true) :
    ∃ ts, T.Perm ts ∧ check ts ts.sum = true := by
  induction extras generalizing us with
  | nil => exact ⟨us,perm.symm,ok⟩
  | cons u extras ih =>
    have hu : u ∈ us := perm.symm.subset List.mem_cons_self
    have p := List.perm_cons_erase hu
    have rest : (us.erase u).Perm (extras ++ T) := (p.symm.trans perm).cons_inv
    rw [List.length_cons,dropRows] at ok
    have next := List.all_eq_true.mp ok u hu
    have s := perm_sum p
    rw [List.sum_cons] at s
    rw [show us.sum-u=(us.erase u).sum by omega] at next
    exact ih rest next

private theorem row_pass {zs ws : List Nat} {nz nw h sh u : Int} {T us : List Int}
    (nd : T.Nodup) (len : T.length=18) (sub : T ⊆ us)
    (ok : rows zs ws nz nw h sh u us = true) :
    ∃ ts, T.Perm ts ∧ terminal zs ws nz nw h sh u ts ts.sum = true := by
  obtain ⟨extras,p⟩ := extraction _ _ nd sub
  have l := p.length_eq
  rw [List.length_append,len] at l
  unfold rows at ok
  rw [show us.length-18=extras.length by omega] at ok
  exact drop_ok (p.trans List.perm_append_comm) ok

private theorem test_pass {zs ws : List Nat} {h u : Int} {hs us : List Int}
    (eq : 19 * norm ws = 19 * norm zs + 20*(u*u-h*h))
    (ok : test zs h hs ws us = true) :
    rows zs ws (norm zs) (norm ws) h hs.sum u us = true := by
  let n := u.natAbs * u.natAbs
  have nn : (n:Int) = u*u := Int.natAbs_mul_self
  have v : 19*(norm ws - norm zs) + 20*(h*h) = 20*(n:Int) := by omega
  unfold test at ok
  dsimp only at ok
  rw [v,if_neg (by omega),if_neg (by simp),
    show (20*(n:Int)).toNat/20=n by omega] at ok
  by_cases ub : 65536 ≤ n
  · simp only [if_pos ub] at ok
    contradiction
  have m : u.natAbs < 0+2^8 := by
    by_cases lim : 256 ≤ u.natAbs
    · have bad := Nat.mul_le_mul lim lim
      exact (ub bad).elim
    · omega
  have rt : root n 8 0 = u.natAbs := exact_root _ _ _ (Nat.zero_le _) m
  rw [if_neg ub,rt,if_neg (by simp [n])] at ok
  split at ok
  · contradiction
  · obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp ok
    rcases (show u=(u.natAbs:Int) ∨ u= -(u.natAbs:Int) by omega) with e|e
    · exact e.symm ▸ pos
    · exact e.symm ▸ neg

end Final

/-- Every genuine configuration satisfies the moment, congruence and
energy constraints. The test can therefore certify its exclusion only
through an impossible pattern. -/
theorem Config.done {Z W R T H J : List Int} {h q : Int} (c : Config Z W R T H J h q)
    {zs ws : List Nat} {hs us : List Int}
    (pz : Z.Perm (signs zs)) (ph : H.Perm hs) (pw : W.Perm (signs ws))
    (sub : T ⊆ us) (ht : test zs h hs ws us = true) : False := by
  obtain ⟨u,ju,eq,tot,bd⟩ := c.bounds
  have z : sq Z = Final.norm zs := (perm_sum (pz.map _)).trans (Final.norm_eq _)
  have w : sq W = Final.norm ws := (perm_sum (pw.map _)).trans (Final.norm_eq _)
  rw [z,w] at eq bd
  obtain ⟨ts,pt,ok⟩ := Final.row_pass c.nt c.lt sub (Final.test_pass eq ht)
  rw [perm_sum ph,perm_sum pt] at tot bd
  rw [show sq T = sq ts from perm_sum (pt.map _)] at bd
  have odd := c.odd
  have rem : (2*h-hs.sum-u-ts.sum)%150 = 75 := by omega
  have val : (2*h-hs.sum-u-ts.sum)/75 = q := by omega
  simp only [Final.terminal,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,rem,val] at ok
  exact c.denied pz pw pt ju (ok.resolve_left (by omega))

end Queen75.Forty
