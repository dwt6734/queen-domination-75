import Queen75.AShape

/-!
Appendix A.5. The extra sum label is zero. We use the coordinate
square sum modulo eight in place of solving for three replacement
labels in the last subcase.
-/
namespace Queen75.Even

private theorem even_residue (z : Int) (hz : z%2 = 0) :
    (z*z)%8 = (2*z)%8 := by
  rw [Int.mul_emod, Int.mul_emod 2]
  have h : z%8=0 ∨ z%8=2 ∨ z%8=4 ∨ z%8=6 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

private theorem odd_residue (z : Int) (hz : z%2 = 1) :
    (z*z)%8 = 1 := by
  rw [Int.mul_emod]
  have h : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

private theorem even_square_sum (l : List Int) (h : ∀ z ∈ l, z%2 = 0) :
    sq l % 8 = (2*l.sum)%8 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have a := even_residue z (h _ List.mem_cons_self)
    have b := ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))
    rw [show sq (z::l) = z*z + sq l by rfl, List.sum_cons]
    omega

private theorem odd_square_sum (l : List Int) (h : ∀ z ∈ l, z%2 = 1) :
    sq l % 8 = (l.length : Int)%8 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have a := odd_residue z (h _ List.mem_cons_self)
    have b := ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))
    rw [show sq (z::l) = z*z + sq l by rfl, List.length_cons]
    omega

/-- With zero sum in the odd part of S, the even part of D has
prescribed sum modulo four. -/
private theorem phase_mod {L e f : Int} {x y t v : List Int}
    (h : Reduced L e f x y t v) (hy : y.sum = 0) : x.sum % 4 = L % 4 := by
  have ev := h.even
  have a := even_square_sum x (fun z hz => (h.sx.mem z hz).2.2.trans ev)
  have b := odd_square_sum y (fun z hz => by have := h.sy.mem z hz; omega)
  have c := odd_square_sum t (fun z hz => by have := h.st.mem z hz; omega)
  have d := even_square_sum v (fun z hz => (h.sv.mem z hz).2.2.trans ev)
  have sy := h.sumy
  have en := h.en
  have ny := h.sy.len
  have nt := h.st.len
  omega

/- A two-entry change with fixed sum determines the squared difference
of the new entries. There are two possible old differences up to sign.
Check only the radius parameter and the absolute new difference. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem no_new_square (a p : Int) (ha : 3 ≤ a) (hb : a ≤ 17)
    (hp : -72 ≤ p) (hq : p ≤ 72) :
    2*gap a + (4*a-39)*(4*a-39) ≠ p*p ∧
    2*gap a + (39-2*a)*(39-2*a) ≠ p*p := by
  have check : (List.range 15).all (fun i =>
      let r := (i:Int) + 3
      (List.range 73).all (fun j =>
        decide (2*gap r + (4*r-39)*(4*r-39) ≠ (j:Int)*j ∧
                2*gap r + (39-2*r)*(39-2*r) ≠ (j:Int)*j))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check (a-3).toNat (List.mem_range.mpr (by omega))
  have hc := of_decide_eq_true
    (List.all_eq_true.mp h p.natAbs (List.mem_range.mpr (by omega)))
  simpa only [show ((a-3).toNat:Int) + 3 = a by omega, Int.natAbs_mul_self'] using hc

private theorem square_differences (x y : Int) :
    (x-y)*(x-y) + (x+y)*(x+y) = 2*(x*x+y*y) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  omega

private theorem two_labels_impossible (a m n w z : Int)
    (ha : 3 ≤ a) (hb : a ≤ 17) (hw : -36 ≤ w ∧ w ≤ 36) (hz : -36 ≤ z ∧ z ≤ 36)
    (hd : m-n = 4*a-39 ∨ m-n = 39-2*a ∨ m-n = -(39-2*a))
    (hs : m+n = w+z) (he : gap a = w*w + z*z - m*m - n*n) : False := by
  have t := square_differences m n
  have u := square_differences w z
  rw [hs] at t
  have h : 2*gap a + (m-n)*(m-n) = (w-z)*(w-z) := by omega
  obtain ⟨hl,hr⟩ := no_new_square a (w-z) ha hb (by omega) (by omega)
  rcases hd with hd|hd|hd
  · rw [hd] at h
    exact hl h
  · rw [hd] at h
    exact hr h
  · rw [hd, Int.neg_mul_neg] at h
    exact hr h


section
variable {L e : Int} {x y t v : List Int}

/-- An omission in the radius 35-L list would force two holes of
midpoint e in the opposite enlarged list. Their distance to e can
only be 1 or L+1. Neither can equal 35-L for an even radius L. -/
private theorem y_is_level (h : Shape L e 0 x y t v) : Level (35-L) y := by
  apply Classical.byContradiction
  intro hmiss
  obtain ⟨n,hr,hn⟩ := not_level hmiss
  have lo := h.low
  have hi := h.high
  have hp := h.ep
  have hl := h.even
  have op := h.holes (n := 0) (by omega : 3 ≤ 35-L) (by omega)
    h.xy.swap (by rw [show 35-(35-L)=L by omega]; exact h.ix) hr hn
    (by have := h.sx.len; omega) (.inl rfl)
  rw [show 35-(35-L)=L by omega] at op
  obtain ⟨w,hw,_,d,hc⟩ := op
  rcases hc with ⟨h0,_⟩|⟨u,hu,_,hne,hs,_⟩
  · contradiction
  unfold Edge at hw hu
  unfold Rim at hr hw hu
  omega

private def XChoice (L e : Int) (x : List Int) : Prop :=
  (x.sum = 0 ∧ sq x = cost L) ∨
  ∃ m : Int, Rim L m ∧ (m-e=37-L ∨ m-e=-(37-L)) ∧ x.sum ≠ 0 ∧
    (-36 ≤ m+x.sum ∧ m+x.sum ≤ 36) ∧
    sq x + m*m = cost L + (m+x.sum)*(m+x.sum) ∧ sq x ≤ cost L + 1296

/-- Up to one replacement, with the gap to the exceptional label
prescribed by the missing endpoints on the opposite side. -/
private theorem x_choice (h : Shape L e 0 x y t v) (hy : (35-L)+2 ∉ y) :
    XChoice L e x := by
  have lo := h.low
  have hi := h.high
  by_cases hx : Level L x
  · obtain ⟨s,q,_⟩ := h.exactCore (by omega) hi h.sx h.ix hx
    exact .inl ⟨s,q⟩
  obtain ⟨m,hr,hm⟩ := not_level hx
  have opp := h.unique (by omega) hi h.xy (by have := h.sy.len; omega) h.ep hr hm
  obtain ⟨nz,w1,w2,eq,ub⟩ := h.single (by omega) hi h.sx h.ix hr hm opp
  refine .inr ⟨m,hr,?_,nz,⟨w1,w2⟩,eq,ub⟩
  unfold Rim at hr
  have rel := h.xy m ((35-L)+2) (by omega) (by omega) (by omega) hm hy
  omega

private theorem gap_eq (h : Shape L e 0 x y t v) (hy : sq y = cost (35-L)) :
    gap (L/2+1) = sq x - cost L + (sq t - cost (35-L)) + (sq v - cost L) := by
  have en := h.en
  have co := h.eqcost
  unfold gap
  omega

/-- If T contains all its reference entries, an omission from V would
give a single missing endpoint w for T with e + sum(t) = -w. Then
the distance from w to e would be L. This contradicts phase_mod. -/
private theorem full_t_forces_v (h : Shape L e 0 x y t v)
    (ht : Level (35-L) (e::t)) (phase : x.sum % 4 = L % 4) : Level L (0::v) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨s,hr,hs⟩ := not_level hn
  have lo := h.low
  have hi := h.high
  have ep := h.ep
  have eo := h.eo
  have ev := h.even
  have sw := h.tv.swap
  rw [show 35-(35-L) = L by omega] at sw
  have op := h.holes (n := 1) (by omega) hi sw h.it hr hs
    (by rw [List.length_cons]; have := h.st.len; omega) (.inr rfl)
  obtain ⟨w,hw,wn,d,hc⟩ := op
  rcases hc with ⟨_,he⟩|⟨u,hu,un,une,mid,_⟩
  · rw [List.sum_cons] at he
    have sx := h.sumx
    unfold Rim at hr
    omega
  · have join (m : Int) (hm : Edge (35-L) m) (nm : m ∉ e::t) : Rim (35-L+2) m := by
      apply hm.resolve_left
      intro hr'
      rcases hr' with rfl | rfl
      · exact nm ht.1
      · exact nm ht.2
    have a := join w hw wn
    have b := join u hu un
    unfold Rim at a b
    omega

/-- If both enlarged lists contain their references, the two
difference lists change by at most one entry each. -/
private theorem full_t (h : Shape L e 0 x y t v)
    (ht : Level (35-L) (e::t)) (hc : XChoice L e x)
    (hy : y.sum = 0) (hyq : sq y = cost (35-L)) : False := by
  have lo := h.low
  have hi := h.high
  have ev := h.even
  have hv := full_t_forces_v h ht (phase_mod h.toReduced hy)
  obtain ⟨ve,_,_,_⟩ := h.exactExtra (by omega) hi h.sv h.iv hv
  have vs : v.sum = 0 := by have := h.sumy; omega
  rw [vs] at ve
  have vq : sq v = cost L := by omega
  obtain ⟨te,tb,_,_⟩ := h.exactExtra (by omega) (by omega) h.st h.it ht
  have sx := h.sumx
  have en := gap_eq h hyq
  rcases hc with ⟨px,qx⟩|⟨m,_,dist,ne,wb,qx,_⟩
  · rw [show t.sum = 0 by omega, Int.add_zero] at te
    apply (no_exchange (L/2+1) (by omega) (by omega)).1
    omega
  · obtain ⟨_,_,ub,vb⟩ := tb (by omega)
    exact two_labels_impossible (L/2+1) m e (m+x.sum) (e+t.sum)
      (by omega) (by omega) wb ⟨ub,vb⟩ (by omega) (by omega) (by omega)

/-- A missing reference label n in T forces a symmetric pair of
omissions in V. A single omission would be zero, already supplied by
the last queen. The two omissions determine the change in energy. -/
private theorem v_pair (h : Shape L e 0 x y t v) (hy : y.sum = 0)
    {n : Int} (hr : Rim (35-L) n) (hn : n ∉ e::t) :
    ∃ w : Int, Edge L w ∧ w ∉ 0::v ∧ (n-e=w ∨ n-e= -w) ∧
      sq v + 2*(w*w) = cost L + 2*((L+2)*(L+2)) := by
  have lo := h.low
  have hi := h.high
  have vs : v.sum = 0 := by have := h.sumy; omega
  have os : (0::v).sum = 0 := by simp [vs]
  have op := h.holes (n := 1) (by omega) (by omega) h.tv
    (by rw [show 35-(35-L) = L by omega]; exact h.iv) hr hn
    (by rw [List.length_cons]; have := h.sv.len; omega) (.inr rfl)
  rw [show 35-(35-L)=L by omega, show 37-(35-L)=L+2 by omega] at op
  obtain ⟨w,hw,wn,d,hc⟩ := op
  rcases hc with ⟨_,he⟩|⟨u,_,_,_,mid,_,en⟩
  · have : w = 0 := by omega
    subst w
    exact (wn List.mem_cons_self).elim
  · refine ⟨w,hw,wn,by omega,?_⟩
    have eq := en rfl
    rw [show u = -w by omega, Int.neg_mul_neg, os,
      show sq (0::v) = sq v by simp [sq]] at eq
    omega

private theorem no_inner_zero (h : Shape L e 0 x y t v) (hy : y.sum = 0)
    (hx : x.sum = 0) {w : Int} (hr : Rim L w) (wn : w ∉ 0::v) : False := by
  have phase := phase_mod h.toReduced hy
  have lo := h.low
  have hi := h.high
  have ep := h.ep
  have eo := h.eo
  have ev := h.even
  have sw := h.tv.swap
  rw [show 35-(35-L)=L by omega] at sw
  have op := h.holes (n := 1) (by omega) hi sw h.it hr wn
    (by rw [List.length_cons]; have := h.st.len; omega) (.inr rfl)
  obtain ⟨m,hm,_,d,hc⟩ := op
  unfold Rim at hr
  rcases hc with ⟨_,he⟩|⟨u,hu,_,une,mid,_⟩
  · rw [List.sum_cons] at he
    have sx := h.sumx
    omega
  · unfold Edge at hm hu
    unfold Rim at hm hu
    omega

/-- At inner radius L, a nonzero change of D forces L=18. At that
radius the maximum possible increase in energy is too small. -/
private theorem inner_v (h : Shape L e 0 x y t v)
    (hc : XChoice L e x) (hy : y.sum = 0) (hyq : sq y = cost (35-L))
    {n w : Int} (hr : Rim (35-L) n) (hw : Rim L w) (wn : w ∉ 0::v)
    (hd : n-e=w ∨ n-e= -w)
    (vs : sq v + 2*(w*w) = cost L + 2*((L+2)*(L+2)))
    (tub : sq t ≤ cost (35-L) + 2592) : False := by
  rcases hc with ⟨hz,_⟩|⟨m,hm,dm,_,_,_,xub⟩
  · exact no_inner_zero h hy hz hw wn
  have en := gap_eq h hyq
  have lo := h.low
  have hi := h.high
  have ep := h.ep
  have ev := h.even
  unfold Rim at hr hw hm
  have l18 : L = 18 := by omega
  have w2 : w*w = 324 := by
    have ha : w = 18 ∨ w = -18 := by omega
    rcases ha with rfl|rfl <;> decide
  rw [w2, l18] at vs
  rw [l18] at en tub xub
  have G : gap ((18:Int)/2+1) = 8436 := by decide
  omega

/-- At outer radius L+2, either just t changes at fixed sum, or the
extra label is e=37 and the two difference lists each replace one
entry. In that case the old entries are L and 35-L. -/
private theorem outer_v (h : Shape L e 0 x y t v)
    (hc : XChoice L e x) (hyq : sq y = cost (35-L))
    {n w : Int} (hr : Rim (35-L) n) (nt : n ∉ e::t) (pt : -n ∈ e::t)
    (hw : Rim (L+2) w) (hd : n-e=w ∨ n-e= -w)
    (vs : sq v + 2*(w*w) = cost L + 2*((L+2)*(L+2)))
    (tne : t.sum = 0 → sq t - cost (35-L) ≠ gap (L/2+1)) : False := by
  have en := gap_eq h hyq
  have sx := h.sumx
  have lo := h.low
  have hi := h.high
  have ep := h.ep
  have ev := h.even
  have w2 : w*w = (L+2)*(L+2) := by
    rcases hw with hm|hm
    · rw [hm]
    · rw [hm,Int.neg_mul_neg]
  rw [w2] at vs
  rcases hc with ⟨hz,qx⟩|⟨m,hm,dm,_,wb,qx,_⟩
  · exact tne (by omega) (by omega)
  unfold Rim at hm hr hw
  have ee : e = 37 := by omega
  have ml : m = L := by omega
  have nm : n = 35-L := by omega
  have it : Inside (35-L) t := by
    intro z zp za zb
    exact (List.mem_cons.mp (h.it z zp za zb)).resolve_left (by omega)
  have in_t : -n ∈ t := (List.mem_cons.mp pt).resolve_left (by omega)
  have out_t : n ∉ t := fun hin => nt (List.mem_cons_of_mem _ hin)
  obtain ⟨_,lb,ub,qt,_⟩ := h.single (by omega) (by omega) h.st it hr out_t in_t
  exact two_labels_impossible (L/2+1) m n (m+x.sum) (n+t.sum)
    (by omega) (by omega) wb ⟨lb,ub⟩ (.inl (by omega)) (by omega) (by omega)

private theorem missing_t (h : Shape L e 0 x y t v)
    (ht : ¬ Level (35-L) (e::t)) (hc : XChoice L e x)
    (hy : y.sum = 0) (hyq : sq y = cost (35-L)) : False := by
  have lo := h.low
  have hi := h.high
  obtain ⟨n,hr,nt⟩ := not_level ht
  have pt := h.unique (by omega) (by omega) h.tv
    (by rw [List.length_cons]; have := h.sv.len; omega) h.ep hr nt
  obtain ⟨tub,tne⟩ := h.double (a := L/2+1) (by omega) (by omega)
    h.st h.it hr nt pt (by omega) (by omega)
  obtain ⟨w,hw,wn,dist,vs⟩ := v_pair h hy hr nt
  rcases hw with hw|hw
  · exact inner_v h hc hy hyq hr hw wn dist vs tub
  · exact outer_v h hc hyq hr nt pt hw dist vs tne

end

/-- Appendix A.5, both cases for the odd difference list. -/
theorem zero_impossible {L e f : Int} {x y t v : List Int}
    (h : Shape L e f x y t v) (hf : f = 0) : False := by
  subst f
  have lo := h.low
  have hi := h.high
  obtain ⟨hy,hyq,miss,_⟩ := h.exactCore (by omega) (by omega) h.sy h.iy (y_is_level h)
  have hc := x_choice h miss
  by_cases ht : Level (35-L) (e::t)
  · exact full_t h ht hc hy hyq
  · exact missing_t h ht hc hy hyq

end Queen75.Even
