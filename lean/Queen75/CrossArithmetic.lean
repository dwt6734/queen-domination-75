import Queen75.CrossBase

/-!
Mixed orthodox boards, I.4. An omitted label forces a segment of
the opposite list, up to the exceptional column. Computing the first
two moments of the forced segments leaves one extra per list. The
closed calculations below check only identities and inequalities in
one segment length, never configurations of queens.
-/
open Queen75.Even
namespace Queen75.Cross

private def negZ (i : Nat) := -z i
private def seg (f : Nat → Int) (k : Nat) := (List.range k).map f

private def Inj (f : Nat → Int) := ∀ i j, f i = f j → i = j

private theorem injZ : Inj z := by
  intro i j h
  unfold z at h
  split at h <;> split at h <;> omega

private theorem injN : Inj negZ := by
  intro i j h
  apply injZ
  unfold negZ at h
  omega

private theorem nodup {f : Nat → Int} (hf : Inj f) (k : Nat) : (seg f k).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp
    (fun {a b} h e => h (hf a b e)) List.nodup_range)

private theorem sumAppend (l m : List Int) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

private theorem sqAppend (l m : List Int) : sq (l ++ m) = sq l + sq m := by
  unfold sq
  rw [List.map_append, sumAppend]

private theorem nn (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]; omega

private theorem upper {x y : Int} (h : -y ≤ x) (g : x ≤ y) : x*x ≤ y*y := by
  have a := Int.mul_self_le_mul_self (show 0 ≤ (x.natAbs:Int) by omega)
    (show (x.natAbs:Int) ≤ y by omega)
  rw [← Int.natCast_mul, Int.natAbs_mul_self] at a
  exact a

private theorem sqNonneg (l : List Int) : 0 ≤ sq l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    change 0 ≤ x*x + sq l
    exact Int.add_nonneg (nn x) ih

private theorem lower {l m : List Int} (nd : l.Nodup) (sub : l ⊆ m) :
    sq l ≤ sq m := by
  obtain ⟨u, hp⟩ := extraction l m nd sub
  have h : sq m = sq (l ++ u) := perm_sum (hp.map _)
  rw [h,sqAppend]
  have := sqNonneg u
  omega

/-- e = 0 for a repeated column and e = 1 for an exceptional column r. -/
private def Grid (f : Nat → Int) (d s : List Int) (e : Nat) (r : Int) :=
  ∀ i j, i+j ≤ 36 → f i ∈ d ∨ f j ∈ s ∨ (e = 1 ∧ f i + f j = 2*r)

private theorem Grid.swap {f : Nat → Int} {d s : List Int} {e : Nat} {r : Int}
    (h : Grid f d s e r) : Grid f s d e r := by
  intro i j hij
  rcases h j i (by omega) with a | b | c
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr (by omega))

private theorem missing {f : Nat → Int} {d s : List Int} {e i : Nat} {r : Int}
    (h : Grid f d s e r) (hi : f i ∉ d) :
    seg f (37-i) ⊆ (if e = 1 then (2*r-f i)::s else s) := by
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  have := List.mem_range.mp hj
  rcases h i j (by omega) with a | b | c
  · contradiction
  · split
    · exact List.mem_cons_of_mem _ b
    · exact b
  · rw [if_pos c.1]
    exact List.mem_cons.mpr (.inl (by omega))

private theorem nonempty {f : Nat → Int} {d s : List Int} {e : Nat} {r : Int}
    (h : Grid f d s e r) (hf : Inj f) (h0 : f 0 = 1 ∨ f 0 = -1)
    (he : sq (seg f 37) = 67525) (hr : -37 ≤ r) (hr' : r ≤ 37)
    (hl : d.length = 0) : 61900 ≤ sq s := by
  have miss : f 0 ∉ d := by rw [List.eq_nil_of_length_eq_zero hl]; simp
  have low := lower (nodup hf _) (missing h miss)
  change sq (seg f 37) ≤ _ at low
  rw [he] at low
  split at low
  · change 67525 ≤ (2*r-f 0)*(2*r-f 0) + sq s at low
    have := upper (x := 2*r-f 0) (y := 75) (by omega) (by omega)
    omega
  · omega

private theorem bothPos {dp sp dm sm : List Int} {e : Nat} {r : Int}
    (hg : Grid z dp sp e r) (hn : Grid negZ dm sm e r)
    (hp : dp.length = sm.length) (hq : dm.length = sp.length)
    (hr : -37 ≤ r) (hr' : r ≤ 37)
    (he : sq dp + sq dm + (sq sp + sq sm) ≤ 72892) :
    0 < dp.length ∧ 0 < dm.length := by
  have h1 := sqNonneg dp
  have h2 := sqNonneg sp
  have h3 := sqNonneg dm
  have h4 := sqNonneg sm
  have hZ : sq (seg z 37) = 67525 := by decide +kernel
  have hN : sq (seg negZ 37) = 67525 := by decide +kernel
  constructor
  · by_cases ht : dp.length = 0
    · have hp' := nonempty hg injZ (by decide) hZ hr hr' ht
      have hn' := nonempty hn.swap injN (by decide) hN hr hr' (by omega)
      omega
    · omega
  · by_cases ht : dm.length = 0
    · have hp' := nonempty hg.swap injZ (by decide) hZ hr hr' (by omega)
      have hn' := nonempty hn injN (by decide) hN hr hr' ht
      omega
    · omega

private structure Extra (f : Nat → Int) (l : List Int) (k : Nat) (a : Int) : Prop where
  bounds : -73 ≤ a ∧ a ≤ 73
  sum : l.sum = (seg f k).sum + a
  energy : sq l = sq (seg f k) + a*a
  tail : ∀ i, k ≤ i → f i ∈ l → a = f i

private theorem force {f : Nat → Int} {d s : List Int} {e k : Nat} {r : Int}
    (hf : Inj f) (hg : Grid f d s e r) (hd : Bounded d)
    (hl : d.length = k+1) (hs : d.length + s.length + e = 38) :
    ∃ a, Extra f d k a := by
  have sub : seg f k ⊆ d := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    have h := List.mem_range.mp hi
    by_cases hm : f i ∈ d
    · exact hm
    have hlen := size (nodup hf _) (missing hg hm)
    simp only [seg,List.length_map,List.length_range] at hlen
    split at hlen
    · rw [List.length_cons] at hlen; omega
    · omega
  obtain ⟨l, hp⟩ := extraction _ _ (nodup hf _) sub
  have h := hp.length_eq
  simp only [seg,List.length_append,List.length_map,List.length_range] at h
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  refine ⟨a,hd a (hp.symm.subset (List.mem_append.mpr (.inr List.mem_cons_self))),?_,?_,?_⟩
  · rw [perm_sum hp,sumAppend]; simp
  · have hx : sq d = sq (seg f k ++ [a]) := perm_sum (hp.map _)
    rw [hx,sqAppend]; simp [sq]
  · intro i hi hm
    rcases List.mem_append.mp (hp.subset hm) with h1|h2
    · obtain ⟨j,hj,hij⟩ := List.mem_map.mp h1
      have := List.mem_range.mp hj
      have := hf j i hij
      omega
    · exact (List.mem_singleton.mp h2).symm


private def B (p q : Nat) := (seg z p).sum - (seg z q).sum
private def E0 (p q : Nat) := 2*(sq (seg z p) + sq (seg z q))

private theorem negSeg (p : Nat) :
    (seg negZ p).sum = -(seg z p).sum ∧ sq (seg negZ p) = sq (seg z p) := by
  unfold seg
  generalize List.range p = l
  induction l with
  | nil => decide
  | cons i l ih =>
    simp only [sq,List.map_cons,List.sum_cons,negZ,Int.neg_mul_neg] at ih ⊢
    omega

private theorem parallelogram (u v : Int) :
    (u+v)*(u+v) + (u-v)*(u-v) = 2*(u*u+v*v) := by
  rw [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_sub,Int.mul_sub]
  omega

/-- This is the discriminant for two remaining labels in [-73,73]
    whose sum is m and whose squared sum is h. -/
private abbrev excluded (m h : Int) :=
  let w := 146-(m.natAbs:Int)
  let d := 2*h-m*m
  d < 0 ∨ d > w*w ∨ d = 3268 ∨ d = 15364 ∨ d = 4132

private theorem impossiblePair {u v m h : Int} (hu : -73 ≤ u ∧ u ≤ 73)
    (hv : -73 ≤ v ∧ v ≤ 73) (hs : u+v = m) (he : u*u+v*v = h)
    (hb : excluded m h) : False := by
  have hz : (u-v)*(u-v) = 2*h - m*m := by
    rw [← hs, ← he]; have := parallelogram u v; omega
  have hl := nn (u-v)
  have hh := upper (x := u-v) (y := 146-(m.natAbs:Int)) (by omega) (by omega)
  have small (a : Int) (ha : -146 ≤ a) (ha' : a ≤ 146) :
      a*a ≠ 3268 ∧ a*a ≠ 15364 ∧ a*a ≠ 4132 := by
    have tbl : (List.range 147).all (fun i =>
        let y := (i:Int)*i
        decide (y ≠ 3268 ∧ y ≠ 15364 ∧ y ≠ 4132)) = true := by decide +kernel
    have t := List.all_eq_true.mp tbl a.natAbs (List.mem_range.mpr (by omega))
    simp only [← Int.natCast_mul, Int.natAbs_mul_self, decide_eq_true_eq] at t
    exact t
  have hn := small (u-v) (by omega) (by omega)
  dsimp only [excluded] at hb
  omega

/-- First label in each residue chosen from the same direction.
    Parameter u equals +1 in I.4.1 and -1 in I.4.2. -/
private abbrev sameCheck (p q : Nat) (u : Int) :=
  let t := B p q + z p + -z q
  excluded (u*t+B p q)
    (70300+u*(2*(t*t)) - E0 p q - z p*z p - (-z q)*(-z q))

private abbrev oppositeCheck (p q : Nat) :=
  E0 p q + 2*(z p*z p) + 2*((B p q + z p)*(B p q + z p)) ≠ 70300

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem tableRep (p q : Nat) (h : p+q = 36) :
    sameCheck p q 1 ∧ oppositeCheck p q := by
  have tbl : (List.range 37).all (fun i =>
    decide (sameCheck i (36-i) 1 ∧ oppositeCheck i (36-i))) = true := by
    decide +kernel
  rw [show q = 36-p by omega]
  exact of_decide_eq_true (List.all_eq_true.mp tbl p (List.mem_range.mpr (by omega)))

private abbrev interiorCheck (p q i j : Nat) :=
  let t := B p q + z (p+i) + -z (q+j)
  E0 p q + z (p+i)*z (p+i) + (-z (q+j))*(-z (q+j)) +
    z (q+i)*z (q+i) + (-z (p+j))*(-z (p+j)) ≠ 70300 - 2*(t*t)

private abbrev exceptionalCheck (p q : Nat) :=
  sameCheck p q (-1) ∧ interiorCheck p q 0 0 ∧ interiorCheck p q 0 1 ∧
    interiorCheck p q 1 0 ∧ interiorCheck p q 1 1 ∧
    (-74 < z p+z q ∧ z p+z q < 74) ∧
    (z (p+1)+z q = -74 ∨ z (p+1)+z q = 74) ∧
    z p+z (q+1) = -(z (p+1)+z q)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem tableExc (p q : Nat) (h : p+q = 35) : exceptionalCheck p q := by
  have tbl : (List.range 36).all (fun i =>
    decide (exceptionalCheck i (35-i))) = true := by
    decide +kernel
  rw [show q = 35-p by omega]
  exact of_decide_eq_true (List.all_eq_true.mp tbl p (List.mem_range.mpr (by omega)))


/-- The four extras are ordered D+, S+, D-, S-. The coefficient u
    records whether the S sum is t or -t. -/
private structure Moment (p q : Nat) (a b c d u t : Int) : Prop where
  ba : -73 ≤ a ∧ a ≤ 73
  bb : -73 ≤ b ∧ b ≤ 73
  bc : -73 ≤ c ∧ c ≤ 73
  bd : -73 ≤ d ∧ d ≤ 73
  ds : B p q + a + c = t
  ss : -B p q + b + d = u*t
  en : E0 p q + a*a + c*c + b*b + d*d = 70300+u*(2*(t*t))

private theorem Moment.swap {p q : Nat} {a b c d u t : Int}
    (hm : Moment p q a b c d u t) (hu : u = 1 ∨ u = -1) :
    Moment q p b a d c u (u*t) := by
  obtain ⟨ha,hb,hc,hd,hD,hS,hE⟩ := hm
  have hB : B q p = -B p q := by unfold B; omega
  have hF : E0 q p = E0 p q := by unfold E0; omega
  refine ⟨hb,ha,hd,hc,?_,?_,?_⟩
  · rw [hB]; omega
  · rw [hB]
    rcases hu with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  · rw [hF]
    rcases hu with rfl|rfl <;>
      simp only [Int.one_mul,Int.neg_mul,Int.mul_neg,Int.neg_neg] at * <;> omega

private theorem sameDirection {p q : Nat} {a b c d u t : Int}
    (hm : Moment p q a b c d u t) (ha : a = z p) (hc : c = -z q)
    (h : sameCheck p q u) : False := by
  obtain ⟨_,hb,_,hd,hD,hS,hE⟩ := hm
  subst a; subst c
  dsimp only [sameCheck] at h
  rw [hD] at h
  exact impossiblePair hb hd (by omega) (by omega) h

private theorem oppositeDirection {p q : Nat} {a b c d t : Int}
    (hm : Moment p q a b c d 1 t) (ha : a = z p) (hd : d = -z p)
    (h : oppositeCheck p q) : False := by
  obtain ⟨_,_,_,_,hD,hS,hE⟩ := hm
  subst a; subst d
  have hc : c = t-(B p q+z p) := by omega
  have hb : b = t+(B p q+z p) := by omega
  rw [hc,hb,Int.neg_mul_neg] at hE
  have := parallelogram t (B p q+z p)
  unfold oppositeCheck at h
  omega

private theorem reps {p q : Nat} {a b c d t : Int} (hp : p+q = 36)
    (hm : Moment p q a b c d 1 t)
    (h1 : a = z p ∨ b = z q) (h2 : c = -z q ∨ d = -z p) : False := by
  obtain ⟨h3,h4⟩ := tableRep p q hp
  obtain ⟨h5,h6⟩ := tableRep q p (by omega)
  have hw := hm.swap (by decide)
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact sameDirection hm h1 h2 h3
  · exact oppositeDirection hm h1 h2 h4
  · exact oppositeDirection hw h1 h2 h6
  · exact sameDirection hw h1 h2 h5

private theorem inner {p q i j : Nat} {a b c d t : Int}
    (hm : Moment p q a b c d (-1) t)
    (ha : a = z (p+i)) (hb : b = z (q+i)) (hc : c = -z (q+j)) (hd : d = -z (p+j))
    (h : interiorCheck p q i j) : False := by
  obtain ⟨_,_,_,_,hD,_,hE⟩ := hm
  subst a; subst b; subst c; subst d
  dsimp only [interiorCheck] at h
  rw [hD] at h
  omega

private theorem shifts {f : Nat → Int} {a b : Int} {p q : Nat}
    (h : Inj f) (hl : a = f (p+1) ∨ b = f q) (hr : a = f p ∨ b = f (q+1)) :
    (a = f (p+0) ∧ b = f (q+0)) ∨ (a = f (p+1) ∧ b = f (q+1)) := by
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · have := h (p+1) p (hl.symm.trans hr); omega
  · exact .inr ⟨hl, hr⟩
  · exact .inl ⟨hr, hl⟩
  · have := h q (q+1) (hl.symm.trans hr); omega

private theorem commonLeft {f : Nat → Int} {a b : Int} {p q : Nat}
    (h : Inj f) (hm : a = f p ∨ b = f q) (hr : a = f p ∨ b = f (q+1)) :
    a = f p := by
  rcases hm with hm|hm
  · exact hm
  rcases hr with hr|hr
  · exact hr
  · have := h q (q+1) (hm.symm.trans hr); omega

private theorem commonRight {f : Nat → Int} {a b : Int} {p q : Nat}
    (h : Inj f) (hm : a = f p ∨ b = f q) (hl : a = f (p+1) ∨ b = f q) :
    b = f q := commonLeft h hm.symm hl.symm


/-- The uncovered part of a sign triangle starts at (p,q). -/
private def Tail (f : Nat → Int) (p q : Nat) (a b : Int) (e : Nat) (r : Int) :=
  ∀ i j : Nat, p ≤ i → q ≤ j → i+j ≤ 36 →
    a = f i ∨ b = f j ∨ (e = 1 ∧ f i + f j = 2*r)

private theorem tail {f : Nat → Int} {m n : List Int} {p q e : Nat} {a b r : Int}
    (hg : Grid f m n e r) (ha : Extra f m p a) (hb : Extra f n q b) :
    Tail f p q a b e r := by
  intro i j hi hj hs
  rcases hg i j hs with h|h|h
  · exact .inl (ha.tail i hi h)
  · exact .inr (.inl (hb.tail j hj h))
  · exact .inr (.inr h)

private theorem Tail.hit {f : Nat → Int} {p q e : Nat} {a b r : Int}
    (h : Tail f p q a b e r) (i j : Nat)
    (hi : p ≤ i) (hj : q ≤ j) (hs : i+j ≤ 36) (hx : e = 1 → f i + f j ≠ 2*r) :
    a = f i ∨ b = f j := by
  rcases h i j hi hj hs with h1|h2|h3
  · exact .inl h1
  · exact .inr h2
  · exact False.elim (hx h3.1 h3.2)

private theorem exc {p q : Nat} {a b c d r t : Int} (hp : p+q = 35)
    (hm : Moment p q a b c d (-1) t)
    (h1 : Tail z p q a b 1 r) (h2 : Tail negZ q p c d 1 r) : False := by
  obtain ⟨hs,h00,h01,h10,h11,hb,hl,hr⟩ := tableExc p q hp
  by_cases hx : r = 37 ∨ r = -37
  · have c1 := h1.hit p q (by omega) (by omega) (by omega) (by omega)
    have c2 := h2.hit q p (by omega) (by omega) (by omega) (by unfold negZ; omega)
    by_cases hy : z (p+1)+z q = 2*r
    · have u := h1.hit p (q+1) (by omega) (by omega) (by omega) (by omega)
      have v := h2.hit q (p+1) (by omega) (by omega) (by omega) (by unfold negZ; omega)
      exact sameDirection hm (commonLeft injZ c1 u) (commonLeft injN c2 v) hs
    · have u := h1.hit (p+1) q (by omega) (by omega) (by omega) (by omega)
      have v := h2.hit (q+1) p (by omega) (by omega) (by omega) (by unfold negZ; omega)
      exact sameDirection (hm.swap (by decide)) (commonRight injZ c1 u)
        (commonRight injN c2 v) (tableExc q p (by omega)).1
  · have u := h1.hit (p+1) q (by omega) (by omega) (by omega) (by omega)
    have v := h1.hit p (q+1) (by omega) (by omega) (by omega) (by omega)
    have w := h2.hit (q+1) p (by omega) (by omega) (by omega) (by unfold negZ; omega)
    have y := h2.hit q (p+1) (by omega) (by omega) (by omega) (by unfold negZ; omega)
    rcases shifts injZ u v with ⟨ha,hb'⟩|⟨ha,hb'⟩ <;>
      rcases shifts injN w y with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact inner hm ha hb' hc hd h00
    · exact inner hm ha hb' hc hd h01
    · exact inner hm ha hb' hc hd h10
    · exact inner hm ha hb' hc hd h11

private theorem reduce {dp sp dm sm : List Int} {e : Nat} {r t u : Int}
    (hl : dp.length + dm.length + e = 38)
    (hp : dp.length = sm.length) (hq : dm.length = sp.length)
    (bdp : Bounded dp) (bsp : Bounded sp) (bdm : Bounded dm) (bsm : Bounded sm)
    (hr : -37 ≤ r) (hr' : r ≤ 37)
    (hd : dp.sum + dm.sum = t) (hs : sp.sum + sm.sum = u*t)
    (he : sq dp + sq dm + (sq sp + sq sm) = 70300+u*(2*(t*t)))
    (he' : 70300+u*(2*(t*t)) ≤ 72892)
    (hg : Grid z dp sp e r) (hn : Grid negZ dm sm e r) :
    ∃ p q a b c d, p+q+e = 36 ∧ Moment p q a b c d u t ∧
      Tail z p q a b e r ∧ Tail negZ q p c d e r := by
  obtain ⟨hP,hQ⟩ := bothPos hg hn hp hq hr hr' (by omega)
  let p := dp.length - 1
  let q := dm.length - 1
  have hp' : dp.length = p+1 := by unfold p; omega
  have hq' : dm.length = q+1 := by unfold q; omega
  obtain ⟨a,ha⟩ := force injZ hg bdp hp' (by omega)
  obtain ⟨b,hb⟩ := force injZ hg.swap bsp (hq.symm.trans hq') (by omega)
  obtain ⟨c,hc⟩ := force injN hn bdm hq' (by omega)
  obtain ⟨d,hd'⟩ := force injN hn.swap bsm (hp.symm.trans hp') (by omega)
  refine ⟨p,q,a,b,c,d,by omega,?_,tail hg ha hb,tail hn hc hd'⟩
  obtain ⟨h1,h2⟩ := negSeg p
  obtain ⟨h3,h4⟩ := negSeg q
  rw [ha.sum,hc.sum,h3] at hd
  rw [hb.sum,hd'.sum,h1] at hs
  rw [ha.energy,hc.energy,hb.energy,hd'.energy,h2,h4] at he
  exact ⟨ha.bounds,hb.bounds,hc.bounds,hd'.bounds,by unfold B; omega,
    by unfold B; omega, by unfold E0; omega⟩

/-- I.4.1. All 38 queens in even columns, one column repeated. -/
theorem no_repeated : repeatedImpossible := by
  intro dp sp dm sm r hl hp hq h1 h2 h3 h4 hr hr' hd hs he hx hy
  have hg : Grid z dp sp 0 r := fun i j h => (hx i j h).imp_right Or.inl
  have hn : Grid negZ dm sm 0 r := fun i j h => (hy i j h).imp_right Or.inl
  have := upper hr hr'
  obtain ⟨p,q,a,b,c,d,hpq,hm,hu,hv⟩ := reduce (t := r) (u := 1) (by omega) hp hq
    h1 h2 h3 h4 (by omega) (by omega) hd (by omega) (by omega) (by omega) hg hn
  exact reps (by omega) hm
    (hu.hit p q (by omega) (by omega) (by omega) (by omega))
    (hv.hit q p (by omega) (by omega) (by omega) (by omega))

/-- I.4.2. One queen in an odd column. The exception can remove
    precisely the grid targets in that column. -/
theorem no_exceptional : exceptionalImpossible := by
  intro dp sp dm sm r t hl hp hq h1 h2 h3 h4 hr hr' _ _ hd hs he hx hy
  have hg : Grid z dp sp 1 r := fun i j h =>
    (hx i j h).imp_right (Or.imp_right fun hh => ⟨rfl,hh⟩)
  have hn : Grid negZ dm sm 1 r := fun i j h =>
    (hy i j h).imp_right (Or.imp_right fun hh => ⟨rfl,hh⟩)
  have := nn t
  obtain ⟨p,q,a,b,c,d,hpq,hm,hu,hv⟩ := reduce (t := t) (u := -1) (by omega) hp hq
    h1 h2 h3 h4 hr hr' hd (by omega) (by omega) (by omega) hg hn
  exact exc (by omega) hm hu hv

end Queen75.Cross
