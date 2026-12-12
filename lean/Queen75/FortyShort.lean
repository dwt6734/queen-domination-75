import Queen75.FortyReflection

/-!
# The shorter axis of an 18 by at least 21 grid

The auxiliary grid in the half-integral case of II.5 has at least
21 columns and exactly 18 rows. Reflection on this shorter axis
compares coefficients through degree 19. At the last order the
term for the 18-element axis has already disappeared.
-/
namespace Queen75.Forty
open Queen75.ZI Queen75.Unpaired

private def P (r i : Nat) := coeff 19 19 (17-(i:Int)+r)
private def Q (r i : Nat) :=
  coeff (19-r) 19 (17-(i:Int)) - coeff 19 (19-r) (17-(i:Int))

private def check (r : Nat) : Bool :=
  if r=1 ∨ r%2=0 ∨ r=19 then decide (Q r (if r=4 then 2 else 0) ≠ 0)
  else decide (P r 0 * Q r 2 ≠ P r 2 * Q r 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem all_rows : (List.range 19).all (fun i => check (i+1)) = true := by
  decide +kernel

private theorem independent {x y u v p q : Int} (det : x*v ≠ u*y)
    (h₁ : p*x + q*y = 0) (h₂ : p*u + q*v = 0) : p=0 ∧ q=0 := by
  have hp : p=0 := by
    by_cases h : p=0
    · exact h
    exfalso
    apply det
    apply Int.eq_of_mul_eq_mul_left h
    have hx := congrArg (fun z => z*v) h₁
    have hu := congrArg (fun z => z*y) h₂
    dsimp only at hx hu
    rw [Int.add_mul,Int.zero_mul,Int.mul_right_comm q y v] at hx
    rw [Int.add_mul,Int.zero_mul] at hu
    rw [← Int.mul_assoc,← Int.mul_assoc]
    omega
  refine ⟨hp,?_⟩
  rw [hp,Int.zero_mul,Int.zero_add] at h₁ h₂
  by_cases hq : q=0
  · exact hq
  have hy := (Int.mul_eq_zero.mp h₁).resolve_left hq
  have hv := (Int.mul_eq_zero.mp h₂).resolve_left hq
  exact False.elim (det (by rw [hy,hv,Int.mul_zero,Int.mul_zero]))

private theorem short_rank {r : Nat} {p q : Int} (lo : 1 ≤ r) (hi : r ≤ 19)
    (zp : r=1 ∨ r%2=0 ∨ r=19 → p=0)
    (e : ∀ i : Nat, i < r → p * P r i + q * Q r i = 0) : p=0 ∧ q=0 := by
  have c := List.all_eq_true.mp all_rows (r-1) (List.mem_range.mpr (by omega))
  rw [show r-1+1=r by omega, check] at c
  by_cases z : r=1 ∨ r%2=0 ∨ r=19
  · rw [if_pos z] at c
    have u := e (if r=4 then 2 else 0) (by split <;> omega)
    rw [zp z, Int.zero_mul, Int.zero_add] at u
    exact ⟨zp z,(Int.mul_eq_zero.mp u).resolve_right (of_decide_eq_true c)⟩
  rw [if_neg z] at c
  exact independent (of_decide_eq_true c) (e 0 lo) (e 2 (by omega))

private theorem neg_nd {xs : List Int} (nx : xs.Nodup) :
    (xs.map Neg.neg).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply nx.imp
  intro x y ne
  change -x ≠ -y
  omega

private theorem pow_neg_even (r : Nat) (hr : r%2=0) : (-1:Int)^r = 1 := by
  have e (m : Nat) : (-1:Int)^(2*m) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, Int.pow_succ, Int.pow_succ, ih]
      decide
  exact (show r=2*(r/2) by omega).symm ▸ e (r/2)

private theorem short_centred {xs ys ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cx : Cover xs ys ds ss)
    (lx : xs.length = 18) (ly : 21 ≤ ys.length)
    (ld : ds.length = 19) (ls : ss.length = 19) (ctr : xs.sum=0) :
    CentredConclusion xs ds ss := by
  let zs := xs.map Neg.neg
  have sz : xs.length = zs.length := by simp [zs]
  have le : ds.length = ss.length := by omega
  have agree : ∀ r, r ≤ 19 → E xs r = E zs r ∧ E ds r = E ss r := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hi
      by_cases z : r=0
      · simp [z,E_zero]
      have hr : 1 ≤ r := by omega
      have pz : r=1 ∨ r%2=0 ∨ r=19 → E zs r - E xs r = 0 := by
        rintro (o|o|o)
        · unfold zs; rw [E_neg,o,E_one,ctr]; simp
        · unfold zs; rw [E_neg,pow_neg_even _ o]; simp
        · rw [E_hi _ _ (by omega),E_hi _ _ (by omega),Int.sub_self]
      have eq : ∀ i : Nat, i < r →
          (E zs r-E xs r)*P r i + (E ds r-E ss r)*Q r i = 0 := by
        intro i h
        have e := compare_reflected (r:=r) (i:=i)
          (j:=xs.length+ys.length+r-(i+2+2*ds.length))
          nx (neg_nd nx) ny cx (reflect_cover cx) le sz (by omega) (by omega) hr
          (fun m hm => (ih m hm (by omega)).1) (fun m hm => (ih m hm (by omega)).2)
          (by omega)
        rw [ld,lx] at e
        exact e
      have e := short_rank hr hi pz eq
      exact ⟨(Int.sub_eq_zero.mp e.1).symm,Int.sub_eq_zero.mp e.2⟩
  refine ⟨?_,mem_of_E le (fun m hm => (agree m (by omega)).2)⟩
  intro x hx
  exact (mem_of_E sz (fun m hm => (agree m (by omega)).1) (-x)).mpr
    (List.mem_map.mpr ⟨_,hx,rfl⟩)

/-- Reflect the shorter axis. The common label set is symmetric about
the same point, whose doubled value is t. -/
theorem short_reflect {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover ys xs ls ls) (lx : xs.length=18)
    (ly : 21 ≤ ys.length) (ll : ls.length=19) :
    ∃ t : Int, 18*t=2*xs.sum ∧ (∀ x ∈ xs, t-x ∈ xs) ∧ ∀ z ∈ ls, t-z ∈ ls := by
  have flip : Cover xs ys (ls.map Neg.neg) ls := by
    intro x hx y hy
    rcases c _ hy _ hx with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr (by rwa [Int.add_comm])
  have r : ∃ t, Reflection xs (ls.map Neg.neg) ls t := by
    apply translate_centre nx ny (by omega) flip
    intro X Y D S nn nm cv ex ey ed es zero
    apply short_centred nn nm cv (by omega) (by omega) _ (by omega) zero
    rw [ed,List.length_map,ll]
  obtain ⟨t,s,sx,sd⟩ := r
  rw [lx] at s
  refine ⟨t,s,sx,?_⟩
  intro z hz
  have := (sd (-z)).mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rwa [show -z+t=t-z by omega] at this

private theorem doubled_sum {xs : List Int} {t : Int} (nx : xs.Nodup)
    (hs : ∀ x ∈ xs, t-x ∈ xs) : 2*xs.sum = (xs.length:Int)*t := by
  have n : (xs.map (fun x => t-x)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact nx.imp (by intro a b ne; omega)
  have s : xs.map (fun x => t-x) ⊆ xs := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hs _ hx
  obtain ⟨r,hr⟩ := Even.extraction _ _ n s
  have l := hr.length_eq
  rw [List.length_append,List.length_map] at l
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at hr
  have e (ys : List Int) : (ys.map (fun x => t-x)).sum = (ys.length:Int)*t-ys.sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,Int.add_mul,
        Int.one_mul,ih]
      omega
  have := Even.perm_sum hr
  rw [e] at this
  omega

private theorem no_extra {Z R H : List Int} {t : Int} (nz : Z.Nodup) (nr : R.Nodup)
    (lz : Z.length=20) (lr : R.length=19) (lh : H.length=19)
    (cz : Cover Z R H H) (sh : ∀ z ∈ H, t-z ∈ H)
    (bound : ∀ x ∈ R, -37 ≤ x ∧ x ≤ 37) (sum : R.sum = -28*t) (te : t%2=0) :
    ∀ y ∈ R, t-y ∈ R := by
  intro y hy
  by_cases h : t-y ∈ R
  · exact h
  let r := (t-y)::R
  have nd : r.Nodup := List.nodup_cons.mpr ⟨h,nr⟩
  have len : r.length=20 := by simp [r,lr]
  have mirror {x z : Int} (hx : x ∈ Z) (hz : z ∈ R) :
      t-z-x ∈ H ∨ t-z+x ∈ H := by
    rcases cz _ hx _ hz with m|m
    · right
      rw [show t-z+x=t-(z-x) by omega]
      exact sh _ m
    · left
      rw [show t-z-x=t-(z+x) by omega]
      exact sh _ m
  have cr : Cover Z r H H := by
    intro x hx z hz
    rcases List.mem_cons.mp hz with h'|h'
    · subst z
      exact mirror hx hy
    · exact cz _ hx _ h'
  have refl : ∀ z ∈ r, t-z ∈ r := by
    intro z hz
    rcases List.mem_cons.mp hz with h'|h'
    · rw [h',show t-(t-y)=y by omega]
      exact List.mem_cons_of_mem _ hy
    by_cases m : t-z ∈ r
    · exact m
    have c : Cover Z ((t-z)::r) H H := by
      intro x hx u hu
      rcases List.mem_cons.mp hu with v|v
      · subst u
        exact mirror hx h'
      · exact cr _ hx _ v
    have n := List.nodup_cons.mpr ⟨m,nd⟩
    have s := Spacing.two_directions nz n (by omega)
      (by rw [List.length_cons,len]; decide) c
    rw [List.length_cons] at s
    omega
  have d := doubled_sum nd refl
  rw [len] at d
  change 2*(t-y+R.sum)=20*t at d
  have := bound y hy
  have e : t-y=y := by omega
  exact e.symm ▸ hy

/-- If the two centred classes and their labels coincide, the separate
covers of the two row classes cannot obey row accounting. No estimate
of the span of the 19-row class is used. -/
theorem short_exclusion {Z R T H U : List Int} (nz : Z.Nodup) (nr : R.Nodup)
    (nt : T.Nodup) (nh : H.Nodup) (nu : U.Nodup) (lz : Z.length=20)
    (lr : R.length=19) (lt : T.length=18) (lh : H.length=19) (lu : 21 ≤ U.length)
    (cz : ZI.Cover Z R H H) (cu : ZI.Cover U T H H)
    (bound : ∀ x ∈ R, -37 ≤ x ∧ x ≤ 37) (acc : R.sum + T.sum + 2*H.sum = 0) : False := by
  obtain ⟨t,st,_,sh⟩ := short_reflect nt nu cu lt lu lh
  have eh := doubled_sum nh sh
  rw [lh] at eh
  have m : R.sum = -28*t := by omega
  have sr := no_extra nz nr lz lr lh cz sh bound m (by omega)
  have er := doubled_sum nr sr
  rw [lr] at er
  have z : t=0 := by omega
  subst t
  simp only [Int.zero_sub] at sh sr
  have zero : 0 ∈ R := by
    by_cases hm : 0 ∈ R
    · exact hm
    have := Imbalance.symmetric_even nr sr hm
    omega
  have sub : Z ⊆ H := by
    intro x hx
    rcases cz _ hx _ zero with d|s
    · simpa using sh _ d
    · simpa using s
  have := size_subset nz sub
  omega

end Queen75.Forty
