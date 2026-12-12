import Queen75.FortyOptions

/-!
# Exhaustiveness of the extreme-axis decomposition

Take the largest magnitude on either remaining axis. If a row attains
it, then its labels determine the pool of column radii. Otherwise the
extreme column has a strict lead. Its 18 different rows exhaust the
18 nonzero labels, and each label then gives just one possible row.
-/
namespace Queen75.Forty
open Queen75.Radii
namespace Extreme

variable {Z W R T H J hs : List Int} {h q : Int}

private theorem test_read (v i : Nat) : readBit v i = true ↔ v.testBit i = true := by
  rw [readBit,beq_iff_eq,Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

private theorem test_pack (ds : List Int) (i : Nat) :
    (pack ds).testBit i = true ↔ ∃ x ∈ ds, slot x = i := by
  induction ds with
  | nil => simp [pack]
  | cons x xs ih =>
    change ((1 <<< slot x) ||| pack xs).testBit i = true ↔ _
    rw [Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    simp

private theorem packed {x : Int} (hx : x ∈ hs) :
    (pack hs).testBit (slot x) = true :=
  (test_pack _ _).mpr ⟨_,hx,rfl⟩

private theorem inclusion {v : Nat} {ts : List Int}
    (hm : ∀ x ∈ ts, v.testBit (slot x)=true) : (v &&& pack ts) = pack ts := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases he : (pack ts).testBit i = true
  · obtain ⟨x,hx,rfl⟩ := (test_pack _ _).mp he
    rw [hm x hx]
    rfl
  · simp [he]

private theorem read_row {t : Int} {w : Nat} (b : -73 ≤ t) (bw : w ≤ 37)
    (hit : t-w ∈ hs ∨ t+w ∈ hs) : (covers (pack hs) w).testBit (slot t) = true := by
  rw [covers,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  rcases hit with hm|hm
  · left
    rw [Bool.and_eq_true,decide_eq_true_eq,show slot t-w=slot (t-w) by unfold slot; omega]
    exact ⟨by unfold slot; omega,packed hm⟩
  · right
    rw [show w+slot t=slot (t+w) by unfold slot; omega]
    exact packed hm

private theorem at_row {t : Int} {w m : Nat} (b : -73 ≤ t ∧ t ≤ 73)
    (wp : w ∈ pool) (wm : w ≤ m) (hit : t-w ∈ hs ∨ t+w ∈ hs) :
    w ∈ atRow (pack hs) (pack (hs.map Neg.neg)) m t := by
  apply List.mem_filter.mpr
  refine ⟨wp,Bool.and_eq_true_iff.mpr ⟨decide_eq_true wm,(test_read ..).mpr ?_⟩⟩
  rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Bool.or_eq_true]
  rcases hit with hm|hm
  · right
    rw [show slot (-t)+w=slot (-(t-w)) by unfold slot; omega]
    exact packed (List.mem_map_of_mem hm)
  · left
    rw [show slot t+w=slot (t+w) by unfold slot; omega]
    exact packed hm

private theorem picked (cs : List Nat) (p : Nat → Bool) (k : Nat)
    (len : (cs.filter p).length=k) : cs.filter p ∈ pickN k cs := by
  induction cs generalizing k with
  | nil => simp at len; simp [pickN,← len]
  | cons x xs ih =>
    have lo := List.length_filter_le p (x::xs)
    rw [List.length_cons] at lo
    rw [pickN,if_neg (by omega)]
    split
    · rename_i zero
      have := beq_iff_eq.mp zero
      rw [List.eq_nil_of_length_eq_zero (show ((x::xs).filter p).length=0 by omega)]
      simp
    · rename_i pos
      rw [List.filter_cons] at len ⊢
      apply List.mem_append.mpr
      split
      · rename_i hp
        rw [if_pos hp,List.length_cons] at len
        exact .inl (List.mem_map.mpr ⟨_,ih (k-1) (by omega),rfl⟩)
      · rename_i hp
        rw [if_neg hp] at len
        exact .inr (ih k len)

private theorem pool_bound {w : Nat} : w ∈ pool ↔ 0 < w ∧ w ≤ 37 ∧ w%2=1 := by
  rw [pool,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [List.mem_range] at hi
    omega
  · intro h
    exact ⟨w/2,List.mem_range.mpr (by omega),by omega⟩

private theorem pool_nd : pool.Nodup := by decide

private theorem selected (c : Config Z W R T H J h q) {cs : List Nat} (sp : cs.Sublist pool)
    (all : ∀ w : Nat, (w:Int) ∈ W → w ∈ cs) :
    ∃ ws ∈ pickN 10 cs, W.Perm (signs ws) := by
  let p (w : Nat) := W.contains (w:Int)
  let ws := cs.filter p
  have nd : ws.Nodup := (pool_nd.sublist sp).sublist List.filter_sublist
  have mem (w : Nat) : w ∈ ws ↔ (w:Int) ∈ W := by
    simp only [ws,p,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun hm => ⟨all w hm,hm⟩⟩
  have sn : (signs ws).Nodup := by
    rw [signs,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨nd.imp (by intro x y ne eq; exact ne (Int.ofNat_inj.mp eq)),nd.imp (by intros; omega),?_⟩
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have pos := c.pw _ ((mem x).mp hx)
    change (x:Int) ≠ -(y:Int)
    omega
  have into : signs ws ⊆ W := by
    intro z hz
    obtain ⟨w,hw,e⟩ := mem_signs.mp hz
    rcases e with rfl|rfl
    · exact (mem w).mp hw
    · exact c.sw _ ((mem w).mp hw)
  have rev : W ⊆ signs ws := by
    intro z hz
    apply mem_signs.mpr
    refine ⟨z.natAbs,(mem _).mpr ?_,by omega⟩
    by_cases h : 0 ≤ z
    · rwa [show (z.natAbs:Int)=z by omega]
    · rw [show (z.natAbs:Int)= -z by omega]
      exact c.sw _ hz
  have lo := Even.size c.nw rev
  obtain ⟨r,pr⟩ := Even.extraction _ _ sn into
  have hi := pr.length_eq
  simp only [signs,List.length_append,List.length_map,c.lw] at hi lo
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at pr
  exact ⟨ws,picked cs p 10 (by change ws.length=10; omega),pr⟩

private theorem row_bound (c : Config Z W R T H J h q) {t : Int} (ht : t ∈ T) :
    -73 ≤ t ∧ t ≤ 73 := by
  have := c.bt _ ht
  have := c.pt _ ht
  omega

private theorem row_hit (c : Config Z W R T H J h q) (ph : H.Perm hs) {t : Int} (ht : t ∈ T)
    {w : Nat} (hw : (w:Int) ∈ W) : t-w ∈ hs ∨ t+w ∈ hs :=
  (c.wt _ hw _ ht).imp (fun m => ph.subset m) (fun m => ph.subset m)

private theorem all_rows (c : Config Z W R T H J h q) (ph : H.Perm hs) {ws : List Nat}
    (perm : W.Perm (signs ws)) : T ⊆ allowed (pack hs) ws := by
  intro t ht
  have b := row_bound c ht
  have odd := c.pt _ ht
  have all : ∀ us : List Nat, us ⊆ ws →
      (jointly (pack hs) us).testBit (slot t) = true := by
    intro us
    induction us with
    | nil =>
      intro _
      change (2^225-1 : Nat).testBit (slot t)=true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      unfold slot
      omega
    | cons w us ih =>
      intro sub
      have hw : (w:Int) ∈ W :=
        perm.symm.subset (mem_signs.mpr ⟨_,sub List.mem_cons_self,.inl rfl⟩)
      have := c.bw _ hw
      change (covers (pack hs) w &&& jointly (pack hs) us).testBit (slot t)=true
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨read_row b.1 (by omega) (row_hit c ph ht hw),
        ih (fun _ hu => sub (List.mem_cons_of_mem _ hu))⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨((t+73)/2).toNat,List.mem_range.mpr
    (by omega),by omega⟩,(test_read ..).mpr (all ws (List.Subset.refl _))⟩

private theorem in_pool (c : Config Z W R T H J h q) {w : Nat} (hw : (w:Int) ∈ W) :
    w ∈ pool := by
  have := c.pw _ hw
  have := c.bw _ hw
  exact pool_bound.mpr (by omega)

private theorem at_column (c : Config Z W R T H J h q) (ph : H.Perm hs)
    {m : Nat} (top : (m:Int) ∈ W) (strict : ∀ t ∈ T, t.natAbs < m)
    {w : Nat} (hw : (w:Int) ∈ W) (wm : w ≤ m) : w ∈ atColumn hs (pack hs) m := by
  let f (x : Int) := if x < 0 then x+m else x-m
  have hz : 0 ∈ hs := ph.subset c.h0
  have sub : T ⊆ (hs.erase 0).map f := by
    intro t ht
    have lt := strict _ ht
    rcases row_hit c ph ht top with d|s
    · exact List.mem_map.mpr ⟨_,(List.mem_erase_of_ne (show t-m ≠ 0 by omega)).mpr d,
        by unfold f; omega⟩
    · exact List.mem_map.mpr ⟨_,(List.mem_erase_of_ne (show t+m ≠ 0 by omega)).mpr s,
        by unfold f; omega⟩
  obtain ⟨r,pr⟩ := Even.extraction _ _ c.nt sub
  have l := pr.length_eq
  rw [List.length_map,List.length_erase_of_mem hz,←ph.length_eq,c.lh,List.length_append,c.lt] at l
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at pr
  apply List.mem_filter.mpr
  refine ⟨in_pool c hw,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true wm,beq_iff_eq.mpr (inclusion ?_)⟩⟩
  intro t ht
  have hm := pr.subset ht
  exact read_row (row_bound c hm).1 (pool_bound.mp (in_pool c hw)).2.1 (row_hit c ph hm hw)

private theorem in_batch (c : Config Z W R T H J h q) (ph : H.Perm hs)
    {cs : List Nat} (sp : cs.Sublist pool) (all : ∀ w : Nat, (w:Int) ∈ W → w ∈ cs) :
    ∃ ws us, (ws,us) ∈ batch (pack hs) cs ∧ W.Perm (signs ws) ∧ T ⊆ us := by
  obtain ⟨ws,hm,p⟩ := selected c sp all
  have sub := all_rows c ph p
  have lo := Even.size c.nt sub
  rw [c.lt] at lo
  refine ⟨ws,_,List.mem_flatMap.mpr ⟨ws,hm,?_⟩,p,sub⟩
  simp [lo]

private theorem max_abs {l : List Int} (hl : 0 < l.length) :
    ∃ x ∈ l, ∀ t ∈ l, t.natAbs ≤ x.natAbs := by
  letI : Std.Antisymm (fun x y : Nat => x ≤ y) := ⟨by intros; omega⟩
  cases h : (l.map Int.natAbs).max? with
  | none =>
    have e := congrArg List.length (List.max?_eq_none_iff.mp h)
    rw [List.length_map,List.length_nil] at e
    omega
  | some m =>
    obtain ⟨hm,ub⟩ := (List.max?_eq_some_iff Nat.le_refl (by intros; omega)
      (fun _ _ _ => Nat.max_le)).mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact ⟨x,hx,fun _ ht => ub _ (List.mem_map_of_mem ht)⟩

private theorem min_m (c : Config Z W R T H J h q) {m : Nat}
    (all : ∀ w ∈ W, w.natAbs ≤ m) : 19 ≤ m := by
  by_cases big : 19 ≤ m
  · exact big
  let small := (List.range 9).map fun i => 2*i+1
  have sub : W ⊆ signs small := by
    intro x hx
    have := c.pw _ hx
    have := all x hx
    exact mem_signs.mpr ⟨x.natAbs,List.mem_map.mpr
      ⟨x.natAbs/2,List.mem_range.mpr (by omega),by omega⟩,by omega⟩
  have n := Even.size c.nw sub
  simp [small,signs,c.lw] at n

private theorem is_max {m : Nat} (lo : 19 ≤ m) (hi : m ≤ 73) (od : m%2=1) :
    m ∈ maxima :=
  List.mem_map.mpr ⟨(m-19)/2,List.mem_range.mpr (by omega),by omega⟩

end Extreme

open Extreme

theorem Config.extreme {Z W R T H J : List Int} {h q : Int}
    (c : Config Z W R T H J h q) {hs : List Int} (ph : H.Perm hs) :
    ∃ ws us, (ws,us) ∈ opts hs ∧ W.Perm (signs ws) ∧ T ⊆ us := by
  obtain ⟨t,ht,topT⟩ := max_abs (show 0 < T.length by rw [c.lt]; decide)
  obtain ⟨x,hx,topW⟩ := max_abs (show 0 < W.length by rw [c.lw]; decide)
  by_cases dom : x.natAbs ≤ t.natAbs
  · have mt (w : Int) (hw : w ∈ W) : w.natAbs ≤ t.natAbs := Nat.le_trans (topW _ hw) dom
    have b := row_bound c ht
    have p := c.pt _ ht
    have mx := is_max (min_m c mt) (by omega) (by omega)
    let cs := atRow (pack hs) (pack (hs.map Neg.neg)) t.natAbs t
    have all (w : Nat) (hw : (w:Int) ∈ W) : w ∈ cs := by
      have := mt _ hw
      exact at_row b (in_pool c hw) (by omega) (row_hit c ph ht hw)
    obtain ⟨ws,us,pair,perm,sub⟩ := in_batch (cs:=cs) c ph List.filter_sublist all
    refine ⟨ws,us,List.mem_flatMap.mpr ⟨_,mx,List.mem_append.mpr
      (.inl (List.mem_append.mpr ?_))⟩,perm,sub⟩
    rcases (show (t.natAbs:Int) = t ∨ -(t.natAbs:Int) = t by omega) with eq|eq
    · left
      rw [eq]
      exact pair
    · right
      rw [eq]
      exact pair
  · have top : (x.natAbs:Int) ∈ W := by
      by_cases pos : 0 ≤ x
      · rwa [show (x.natAbs:Int)=x by omega]
      · rw [show (x.natAbs:Int)= -x by omega]
        exact c.sw _ hx
    have b := c.bw _ hx
    have p := c.pw _ hx
    have mx := is_max (min_m c topW) (by omega) (by omega)
    have lt (r : Int) (hr : r ∈ T) : r.natAbs < x.natAbs := by
      have := topT r hr
      omega
    have all (w : Nat) (hw : (w:Int) ∈ W) : w ∈ atColumn hs (pack hs) x.natAbs := by
      have := topW _ hw
      exact at_column c ph top lt hw (by omega)
    obtain ⟨ws,us,pair,perm,sub⟩ := in_batch (cs:=atColumn hs (pack hs) x.natAbs) c ph List.filter_sublist all
    refine ⟨ws,us,List.mem_flatMap.mpr ⟨_,mx,List.mem_append.mpr (.inr ?_)⟩,perm,sub⟩
    rw [if_pos (show x.natAbs ≤ 37 by omega)]
    exact pair

end Queen75.Forty
