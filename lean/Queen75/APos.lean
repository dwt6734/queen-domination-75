import Queen75.AShape

/-!
Appendix A.4. The last queen has two positive labels. We use the
boundary and replacement statements of A.3 through Shape. The arguments
below the boundary reduction are symbolic and involve no enumeration.
-/
namespace Queen75.Even

/-- Two omitted labels on the same side with positive midpoint f.
Exactly one has magnitude K. The midpoint and the common distance are
1 and K+1 in some order. -/
private theorem pairGeometry {K u w f : Int} (hk : 3 ≤ K)
    (hu : Edge K u) (hw : Edge K w) (hn : u ≠ w) (he : u+w = 2*f) (hf : 0 < f) :
    (Rim K u ∨ Rim K w) ∧
    ((f = K+1 ∧ (w-f = 1 ∨ w-f = -1)) ∨
      (f = 1 ∧ (w-f = K+1 ∨ w-f = -(K+1)))) := by
  unfold Edge Rim at hu hw
  unfold Rim
  omega

private theorem meetFlip {J K e f : Int} {l r : List Int}
    (h : Meet J e f l r) (hj : J+K = 35) : Meet K f e r l := by
  rw [show K = 35-J by omega]
  exact h.swap

/-- An omission on a side without an extra label forces one on the
other side, and determines the sum and the two possible distances. -/
private theorem acrossCore (laws : Laws) {J K e f m : Int} {l r : List Int}
    (hj : 3 ≤ J) (hk : 3 ≤ K) (hj' : J+K=35)
    (h : Meet J e f l r) (hr : Side K r) (hi : Inside K r)
    (hm : Rim J m) (hn : m ∉ l) (hf : 0 < f) :
    (∃ w, Rim K w ∧ w ∉ r) ∧ r.sum = -2*f ∧
      ((f=K+1 ∧ (m-e=1 ∨ m-e= -1)) ∨
       (f=1 ∧ (m-e=K+1 ∨ m-e= -(K+1)))) := by
  have hc : 35-J = K := by omega
  have hw := laws.holes (n := 0) hj (by omega) h (by rw [hc]; exact hi) hm hn
    (by have := hr.len; omega) (.inl rfl)
  rw [hc] at hw
  obtain ⟨w,ew,nw,dist,⟨h0,_⟩|⟨u,eu,nu,ne,mid,sum,_⟩⟩ := hw
  · contradiction
  obtain ⟨rim,geom⟩ := pairGeometry hk eu ew ne mid hf
  refine ⟨?_,sum rfl,by omega⟩
  rcases rim with ru|rw
  · exact ⟨u,ru,nu⟩
  · exact ⟨w,rw,nw⟩


/-- An extra label above the rim cannot contribute to the interior.
The only possible replacement on an incomplete side is m ↦ m+l.sum. -/
private theorem outside (laws : Laws) {J e f m : Int} {l r : List Int}
    (hj : 3 ≤ J) (hj' : J ≤ 32) (h : Meet J e f (e::l) r)
    (sl : Side J l) (hr : (r.length:Int) ≤ 37-J)
    (hi : Inside J (e::l)) (ho : J < e) (hm : Rim J m) (hn : m ∉ e::l) :
    l.sum ≠ 0 ∧ m+l.sum ≤ 36 := by
  have hi' : Inside J l := by
    intro z hz hz1 hz2
    exact (List.mem_cons.mp (hi z hz hz1 hz2)).resolve_left (by omega)
  have hp := laws.unique hj hj' h hr (by omega) hm hn
  have hp' : -m ∈ l := by
    exact (List.mem_cons.mp hp).resolve_left (by unfold Rim at hm; omega)
  have hn' : m ∉ l := fun hh => hn (List.mem_cons_of_mem _ hh)
  have hh := laws.single hj hj' sl hi' hm hn' hp'
  exact ⟨hh.1,hh.2.2.1⟩

/-- The larger extra label H (here e) has reference radius J=f-1
and is outside its reference. The common distance 36 leaves just one
possible omission in the opposite enlarged reference. -/
private theorem largeSide (laws : Laws) {J K e f : Int} {l r : List Int}
    (hj : 3 ≤ J) (hk : 3 ≤ K) (hj' : J+K=35)
    (h : Meet J e f (e::l) (f::r)) (sl : Side J l) (sr : Side K r)
    (il : Inside J (e::l)) (ir : Inside K (f::r))
    (he : e=K+1) (hf : f=J+1) (hb : 19 ≤ e)
    (ls : l.sum = 2*e) (rs : r.sum = 2*f) : False := by
  have hl : ¬Level J (e::l) := by
    intro hlev
    have hbounds := (laws.exactExtra hj (by omega) sl il hlev).2.1 (by omega)
    omega
  obtain ⟨m,hm,hn⟩ := not_level hl
  have rlen : ((f::r).length:Int) = K+2 := by
    rw [List.length_cons]; have := sr.len; omega
  have hbound := (outside laws hj (by omega) h sl (by omega) il
    (by omega) hm hn).2
  have dist : m-e = -36 := by unfold Rim at hm; omega
  have hw := laws.holes (n := 1) hj (by omega) h (by rw [show 35-J=K by omega]; exact ir)
    hm hn (by omega) (.inr rfl)
  rw [show 35-J=K by omega] at hw
  obtain ⟨w,ew,_,dw,⟨_,sw⟩|⟨u,eu,_,ne,mid,_,_⟩⟩ := hw
  · rw [List.sum_cons] at sw
    unfold Edge Rim at ew
    omega
  · have := (pairGeometry hk eu ew ne mid (by omega)).2
    omega

/-- A.4.1. The first pair of lists has no extra labels. If one misses
a rim entry, both sums are determined, and the extra labels must add to 37. -/
private theorem changedCore {L e f : Int} {x y t v : List Int}
    (h : Shape L e f x y t v) (hf : 0 < f)
    (hmiss : ¬(Level L x ∧ Level (35-L) y)) : False := by
  have lo := h.low
  have hi := h.high
  have hm : ∃ m, Rim L m ∧ m ∉ x := by
    by_cases hx : Level L x
    · obtain ⟨w,hw,hn⟩ := not_level (fun hy => hmiss ⟨hx,hy⟩)
      exact (acrossCore h.toLaws (by omega) (by omega) (by omega) h.xy.swap
        h.sx h.ix hw hn h.ep).1
    · exact not_level hx
  obtain ⟨m,rm,nm⟩ := hm
  obtain ⟨⟨w,rw',nw⟩,sy,gy⟩ := acrossCore h.toLaws (by omega) (by omega)
    (by omega) h.xy h.sy h.iy rm nm hf
  obtain ⟨_,sx,gx⟩ := acrossCore h.toLaws (by omega) (by omega)
    (by omega) h.xy.swap h.sx h.ix rw' nw h.ep
  have fe := h.fe
  have fg : f=35-L+1 := by omega
  have eg : e=L+1 := by unfold Rim at rm; omega
  have st : t.sum = 2*e := by have := h.sumx; omega
  have sv : v.sum = 2*f := by have := h.sumy; omega
  by_cases he : 19 ≤ e
  · exact largeSide h.toLaws (by omega) (by omega) (by omega) h.tv h.st h.sv
      h.it h.iv eg fg he st sv
  · exact largeSide h.toLaws (by omega) (by omega) (by omega)
      (meetFlip h.tv (by omega)) h.sv h.st h.iv h.it fg eg (by omega) sv st


/-- For a zero-sum core side, the prescribed gap cannot arise on
that side alone. At most two entries can change. -/
private theorem costBound (laws : Laws) {J e f a : Int} {l r : List Int}
    (hj : 3 ≤ J) (hj' : J ≤ 32) (h : Meet J e f (e::l) r)
    (sl : Side J l) (hr : (r.length:Int) ≤ 37-J)
    (hi : Inside J (e::l)) (he : 0 < e) (hz : l.sum=0)
    (ha : 1 ≤ a) (ha' : a ≤ 19) :
    sq l ≤ cost J + 2592 ∧ sq l - cost J ≠ gap a := by
  by_cases lev : Level J (e::l)
  · have hx := (laws.exactExtra hj hj' sl hi lev).1
    rw [hz,Int.add_zero] at hx
    have := (no_exchange a ha ha').1
    omega
  · obtain ⟨m,hm,hn⟩ := not_level lev
    have hp := laws.unique hj hj' h hr he hm hn
    obtain ⟨hb,hg⟩ := laws.double hj hj' sl hi hm hn hp ha ha'
    exact ⟨hb,hg hz⟩

/-- A zero-sum core whose energy differs from the reference must have
its extra label in range and an omission on the rim. -/
private theorem changedExtra (laws : Laws) {J e f : Int} {l r : List Int}
    (hj : 3 ≤ J) (hj' : J ≤ 32) (h : Meet J e f (e::l) r)
    (sl : Side J l) (hr : (r.length:Int) ≤ 37-J)
    (hi : Inside J (e::l)) (hz : l.sum=0) (hx : sq l ≠ cost J) :
    e ≤ J ∧ ∃ m, Rim J m ∧ m ∉ e::l := by
  have hl : ¬ Level J (e::l) := by
    intro lev
    have hc := (laws.exactExtra hj hj' sl hi lev).1
    rw [hz,Int.add_zero] at hc
    omega
  obtain ⟨m,hm,hn⟩ := not_level hl
  refine ⟨?_,m,hm,hn⟩
  by_cases ho : J < e
  · exact False.elim ((outside laws hj hj' h sl hr hi ho hm hn).1 hz)
  · omega

/-- With one hole the missing label is -f. With two, a positive
midpoint inside the reference can only be 1. -/
private theorem acrossExtra (laws : Laws) {J K e f m : Int} {l r : List Int}
    (hj : 3 ≤ J) (hk : 3 ≤ K) (hj' : J+K=35)
    (h : Meet J e f l (f::r)) (hr : Side K r) (hi : Inside K (f::r))
    (hm : Rim J m) (hn : m ∉ l) (hf : 0 < f) (hf' : f ≤ K) (hz : r.sum=0) :
    (f=K ∧ (m-e=2*f ∨ m-e= -(2*f))) ∨
      (f=1 ∧ (m-e=K+1 ∨ m-e= -(K+1))) := by
  have hc : 35-J = K := by omega
  have hw := laws.holes (n := 1) hj (by omega) h (by rw [hc]; exact hi) hm hn
    (by rw [List.length_cons]; have := hr.len; omega) (.inr rfl)
  rw [hc] at hw
  obtain ⟨w,ew,_,dist,⟨_,sum⟩|⟨u,eu,_,ne,mid,_,_⟩⟩ := hw
  · rw [List.sum_cons] at sum
    unfold Edge Rim at ew
    omega
  · have := (pairGeometry hk eu ew ne mid hf).2
    omega

/-- A.4.2. With the first pair complete, both members of the other pair
have to change. The only possible radius gives a gap larger than the
cost of four replacements. -/
private theorem fixedCore {L e f : Int} {x y t v : List Int}
    (h : Shape L e f x y t v) (hf : 0 < f)
    (hle : Level L x ∧ Level (35-L) y) : False := by
  have lo := h.low
  have hi := h.high
  obtain ⟨sx,ex,_,_⟩ := h.exactCore (by omega) hi h.sx h.ix hle.1
  obtain ⟨sy,ey,_,_⟩ := h.exactCore (by omega) (by omega) h.sy h.iy hle.2
  have st : t.sum = 0 := by have := h.sumx; omega
  have sv : v.sum = 0 := by have := h.sumy; omega
  have ht : ((e::t).length:Int) ≤ 37-L := by
    rw [List.length_cons]; have := h.st.len; omega
  have hv : ((f::v).length:Int) ≤ 37-(35-L) := by
    rw [List.length_cons]; have := h.sv.len; omega
  have hvt : Meet L f e (f::v) (e::t) := meetFlip h.tv (by omega)
  have ha : 1 ≤ L/2+1 := by omega
  have hb : L/2+1 ≤ 19 := by omega
  obtain ⟨bt,nt⟩ := costBound h.toLaws (by omega) (by omega) h.tv h.st hv
    h.it h.ep st ha hb
  obtain ⟨bv,nv⟩ := costBound h.toLaws (by omega) (by omega) hvt h.sv ht
    h.iv hf sv ha hb
  have eq : sq t - cost (35-L) + (sq v - cost L) = gap (L/2+1) := by
    have := h.en
    unfold gap; rw [← h.eqcost]; omega
  obtain ⟨be,m,rm,nm⟩ := changedExtra h.toLaws (by omega) (by omega) h.tv
    h.st hv h.it st (by omega)
  obtain ⟨bf,n,rn,nn⟩ := changedExtra h.toLaws (by omega) (by omega) hvt
    h.sv ht h.iv sv (by omega)
  have gx := acrossExtra h.toLaws (by omega) (by omega) (by omega)
    h.tv h.sv h.iv rm nm hf bf sv
  have gy := acrossExtra h.toLaws (by omega) (by omega) (by omega)
    hvt h.st h.it rn nn h.ep be st
  have dist : m-e = n-f ∨ m-e = -(n-f) := by
    unfold Rim at rm rn
    exact h.tv m n (by omega) (by omega) (by omega) nm nn
  have fe := h.fe
  have eo := h.eo
  have hL : L = 12 := by omega
  rw [hL] at eq bt bv
  rw [show gap (12/2+1) = 6216 by decide] at eq
  omega

/-- Appendix A.4. The extra sum label cannot be positive. -/
theorem pos_impossible {L e f : Int} {x y t v : List Int}
    (h : Shape L e f x y t v) (hf : 0 < f) : False := by
  by_cases hlev : Level L x ∧ Level (35-L) y
  · exact fixedCore h hf hlev
  · exact changedCore h hf hlev

end Queen75.Even
