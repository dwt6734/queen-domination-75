import Queen75.BoardReflection
import Queen75.FullMoments

/-!
Part II.5. Full reflection for forty by thirty-seven.
In ReflectRank the same coefficient rows as for forty by thirty-eight
remain available. At odd orders from 3 on we can still use indices
0 and 2. At order 1 only index 0 is needed.

Coordinates have origin at the board centre. The two integer means
a and b refer to the original (zero-based) column parities 0 and 1.
-/
namespace Queen75.Forty
open Queen75.BoardReflection
open Queen75.Imbalance (distinct nd_distinct nd_min mem_distinct)
structure Pair (qs : List Cell) (j : Nat) (a b : Int) : Prop where
  dom : Dominates 75 qs
  bal : Balanced19 qs
  len : qs.length = 38
  idx : j ≤ 1
  col0 : vc qs 0 = 20
  col1 : vc qs 1 = 20
  row : vr qs j = 19
  other : vr qs (1-j) = 18
  left : Axis (columns qs 0) (rows qs j) (groupAt qs 0 j) a
  right : Axis (columns qs 1) (rows qs j) (groupAt qs 1 j) b
  bounds : -18 ≤ a ∧ a ≤ 18 ∧ -18 ≤ b ∧ b ≤ 18
  nx : (Full.cols qs).length = 40
  ny : (Full.rows qs).length = 37
  reflect : ZI.Reflection (Full.cols qs) (Full.diff qs) (Full.plus qs) (a+b)
  labels : ((Full.diff qs).map (·+(a+b))).Perm (Full.plus qs)
  ndD : (Full.diff qs).Nodup
  ndS : (Full.plus qs).Nodup

variable {qs : List Cell} {j : Nat} {a b : Int}

private theorem from_sub {xs ys : List Int} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (same : xs.length=ys.length) : xs.Perm ys := by
  obtain ⟨r,h⟩ := Even.extraction _ _ nd sub
  have := h.length_eq
  rw [List.length_append] at this
  rw [List.eq_nil_of_length_eq_zero (show r.length=0 by omega),List.append_nil] at h
  exact h.symm

private theorem split (ts : List Nat) :
    ((Spacing.linesOf ts 0) ++ (Spacing.linesOf ts 1)).Perm (vacant 75 ts) := by
  have hp : (fun x : Nat => !(id x%2 == 0)) = (fun x : Nat => id x%2 == 1) := by
    funext x
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> simp [h]
  have p := List.filter_append_perm (fun x => id x%2 == 0) (vacant 75 ts)
  rw [hp] at p
  exact p

private theorem sum_join (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

private theorem mean_to_sum {xs ys : List Nat} {gs : List Cell}
    (h : Axis xs ys gs a) : (Full.axis xs).sum = 20*a := by
  have e (l : List Nat) : (Full.axis l).sum =
      (coords l a).sum + ((coords l a).length:Int)*a := by
    induction l with
    | nil => simp [Full.axis,coords]
    | cons x xs ih =>
      simp only [Full.axis,coords,Spacing.shift,List.map_cons,List.sum_cons,List.length_cons,
        Int.ofNat_succ,Int.add_mul,Int.one_mul] at ih ⊢
      omega
  rw [e,h.sum,h.size]
  omega

/-- Equal support on the two directions suffices. A repeat in the
common label support would give at most 37 distinct labels each way. -/
private theorem matching {xs ys ds ss : List Int} {t : Int} (nx : xs.Nodup)
    (ny : ys.Nodup) (cov : ZI.Cover xs ys ds ss) (lx : xs.length=40)
    (ly : ys.length=37) (ld : ds.length=38) (ls : ss.length=38)
    (r : ZI.Reflection xs ds ss t) :
    (ds.map (·+t)).Perm ss ∧ ds.Nodup ∧ ss.Nodup := by
  have c : ZI.Cover xs ys (distinct ds) ((distinct ds).map (·+t)) := by
    intro x hx y hy
    rcases cov x hx y hy with h|h
    · exact .inl (mem_distinct.mpr h)
    · have m : y+x-t ∈ ds := (r.2.2 _).mpr (by simpa using h)
      exact .inr (List.mem_map.mpr ⟨_,mem_distinct.mpr m,by omega⟩)
  have bd := Spacing.two_directions nx ny (by omega) (by omega) c
  rw [List.length_map] at bd
  have nd := nd_min (l:=ds) (by omega)
  have np : (ds.map (·+t)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intro x y ne; omega)
  have incl : ds.map (·+t) ⊆ ss := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (r.2.2 x).mp hx
  have perm := from_sub np incl (by rw [List.length_map,ld,ls])
  exact ⟨perm,nd,perm.nodup np⟩

theorem board_pair (dom : Dominates 75 qs) (bal : Balanced19 qs) (len : qs.length=38)
    (idx : j ≤ 1) (x0 : vc qs 0 = 20) (x1 : vc qs 1 = 20)
    (r : vr qs j = 19) (s : vr qs (1-j) = 18) : ∃ a b, Pair qs j a b := by
  obtain ⟨a,ax,ab⟩ := board_columns dom bal x0 (Nat.le_of_eq r.symm)
  obtain ⟨b,bx,bb⟩ := board_columns dom bal x1 (Nat.le_of_eq r.symm)
  have nx : (Full.cols qs).length = 40 := by
    have p := parity_lengths id (vacant 75 (qs.map Prod.fst))
    unfold vc at x0 x1
    rw [Full.cols,Full.axis,List.length_map,←p,x0,x1]
  have ny : (Full.rows qs).length = 37 := by
    have p := parity_lengths id (vacant 75 (qs.map Prod.snd))
    show (Full.axis (vacant 75 (qs.map Prod.snd))).length = 37
    rw [Full.axis,List.length_map,←p]
    change vr qs 0 + vr qs 1 = 37
    rcases (show j=0 ∨ j=1 by omega) with hj|hj <;>
      subst j <;> simp only [Nat.reduceSub] at r s <;> omega
  have ld : (Full.diff qs).length = 38 := by simp [Full.diff,len]
  have ls : (Full.plus qs).length = 38 := by simp [Full.plus,len]
  have cov := Full.on_grid dom
  obtain ⟨t,ref⟩ := ZI.reflect (Full.cols_nd _) (Full.rows_nd _) cov (by omega)
    (by rw [nx,ny,ld]; unfold ZI.Width; decide)
  have p : (Full.axis (columns qs 0) ++ Full.axis (columns qs 1)).Perm (Full.cols qs) := by
    unfold Full.cols Full.axis
    rw [← List.map_append]
    exact (split _).map _
  have m := Even.perm_sum p
  rw [sum_join,mean_to_sum ax,mean_to_sum bx] at m
  have eq := ref.1
  rw [nx] at eq
  have he : t = a+b := by omega
  subst t
  obtain ⟨pl,nd,ns⟩ := matching (Full.cols_nd _) (Full.rows_nd _) cov nx ny ld ls ref
  exact ⟨a,b,dom,bal,len,idx,x0,x1,r,s,ax,bx,⟨ab.1,ab.2,bb⟩,nx,ny,ref,pl,nd,ns⟩

private theorem reflect_column (h : Pair qs j a b) (x : Int)
    (hx : x ∈ coords (columns qs 0) a) {i : Nat} (e : (a+b)%2 = i) (c : Int) :
    b-x-c ∈ coords (columns qs i) c := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm,he⟩ := List.mem_filter.mp hu
  have pu : u%2=0 := beq_iff_eq.mp he
  have full : (u:Int)-37 ∈ Full.cols qs := List.mem_map.mpr ⟨u,hm,rfl⟩
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (h.reflect.2.1 _ full)
  have pv : v%2=i := by omega
  exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr pv⟩,
    by unfold Spacing.shift; omega⟩

private theorem flip_sum (l : List Int) (t : Int) :
    (l.map (fun x => t-x)).sum = (l.length:Int)*t-l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul]
    omega

/-- When reflection preserves column parity, the two integral means
are the same. -/
theorem Pair.even (h : Pair qs j a b) (ev : (a+b)%2=0) : a=b := by
  let xs := coords (columns qs 0) a
  have nd : (xs.map (fun x => b-a-x)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h.left.nd.imp (by intro x y ne; omega)
  have sub : xs.map (fun x => b-a-x) ⊆ xs := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [show b-a-x=b-x-a by omega]
    exact reflect_column h _ hx (i:=0) ev a
  have e := Even.perm_sum (from_sub nd sub (List.length_map _))
  rw [flip_sum] at e
  unfold xs at e
  rw [h.left.size,h.left.sum] at e
  omega

/-- Reflection in an odd twice-mean interchanges the two column
classes. It also interchanges the two colours of labels, so both
common label sets coincide directly by parity. -/
theorem Pair.odd (h : Pair qs j a b) (od : (a+b)%2=1) :
    (coords (columns qs 0) a).Perm (coords (columns qs 1) b) ∧
    (diff (groupAt qs 0 j) a 0).Perm (diff (groupAt qs 1 j) b 0) := by
  constructor
  · apply from_sub h.left.nd _ (h.left.size.trans h.right.size.symm)
    intro x hx
    have z := h.right.sym _ (reflect_column h _ hx (i:=1) od b)
    rwa [show -(b-x-b) = x by omega] at z
  · refine from_sub (h.left.ndD 0) ?_ ?_
    · intro z hz
      obtain ⟨_,mp,rfl⟩ := List.mem_map.mp hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mp
      obtain ⟨mem,k⟩ := List.mem_filter.mp hp
      have kp : (p.1+p.2)%2=(0+j)%2 := beq_iff_eq.mp k
      have pd : (p.2:Int)-(p.1:Int) ∈ Full.diff qs := List.mem_map.mpr ⟨p,mem,rfl⟩
      obtain ⟨q,hq,e⟩ := List.mem_map.mp ((h.reflect.2.2 _).mp pd)
      have kq : (q.1+q.2)%2 = (1+j)%2 := by omega
      have g : q ∈ groupAt qs 1 j := List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr kq⟩
      apply (h.right.labels 0).symm.subset
      have m : Spacing.move (37+b) (37+0) q ∈
          (groupAt qs 1 j).map (Spacing.move (37+b) (37+0)) := List.mem_map.mpr ⟨_,g,rfl⟩
      exact List.mem_map.mpr ⟨_,m,by simp only [Spacing.move,Spacing.shift]; omega⟩
    · simp only [diff,Spacing.D,List.length_map,h.left.num,h.right.num]


private theorem add_sum (l : List Int) (t : Int) :
    (l.map (·+t)).sum = l.sum + (l.length:Int)*t := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,
      Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

theorem Pair.sums (h : Pair qs j a b) :
    (Full.cols qs).sum = 20*(a+b) ∧ (Full.qX qs).sum = 19*(a+b) := by
  have s := h.reflect.1
  rw [h.nx] at s
  have e := Even.perm_sum h.labels
  rw [add_sum,(Full.labels qs).1,(Full.labels qs).2.1,
    show (Full.diff qs).length = 38 by simp [Full.diff,h.len]] at e
  omega

private theorem bounded_sum {xs : List Int} (hb : ∀ x ∈ xs, -37 ≤ x ∧ x ≤ 37) :
    -37*(xs.length:Int) ≤ xs.sum ∧ xs.sum ≤ 37*(xs.length:Int) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have := hb _ List.mem_cons_self
    have := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,List.sum_cons]
    omega

/-- The three repeated column occurrences have sum 39(a+b). -/
theorem Pair.repeated (h : Pair qs j a b) (ok : Legal 75 qs) :
    ∃ r : List Int, r ⊆ Full.qX qs ∧ (∀ x ∈ r, -37 ≤ x ∧ x ≤ 37) ∧
      r.length = 3 ∧ r.sum = 39*(a+b) ∧
      Even.sq (Full.qX qs) + Even.sq (Full.cols qs) = 35150 + Even.sq r := by
  have legal : ∀ i ∈ qs.map Prod.fst, i < 75 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (ok.2 p hp).1
  obtain ⟨r,sub,bd,len,s,e⟩ := Full.accounting legal
  rw [List.length_map,h.len,show (vacant 75 (qs.map Prod.fst)).length = 40 by
    simpa only [Full.cols,Full.axis,List.length_map] using h.nx] at len
  change (Full.qX qs).sum + (Full.cols qs).sum = r.sum at s
  rw [h.sums.1,h.sums.2] at s
  exact ⟨r,sub,bd,by omega,by omega,e⟩

theorem Pair.limit (h : Pair qs j a b) (ok : Legal 75 qs) :
    -2 ≤ a+b ∧ a+b ≤ 2 := by
  obtain ⟨r,_,bd,len,s,_⟩ := h.repeated ok
  have := bounded_sum bd
  rw [len,s] at this
  omega


theorem Pair.row_sums (h : Pair qs j a b) (ok : Legal 75 qs) :
    (Full.qY qs).sum + (Full.rows qs).sum = 0 ∧
    Even.sq (Full.qY qs) + Even.sq (Full.rows qs) = 35150 := by
  have legal : ∀ i ∈ qs.map Prod.snd, i < 75 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (ok.2 p hp).2
  obtain ⟨r,_,_,len,s,e⟩ := Full.accounting legal
  rw [List.length_map,h.len,show (vacant 75 (qs.map Prod.snd)).length = 37 by
    simpa only [Full.rows,Full.axis,List.length_map] using h.ny] at len
  rw [List.eq_nil_of_length_eq_zero (show r.length = 0 by omega)] at s e
  exact ⟨s,e⟩

private theorem sum_parity (ps : List Cell) :
    ((Full.qX ps).sum + (Full.qY ps).sum)%2 =
      ((byParity squareSum ps 1).length:Int)%2 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    rcases (show (p.1+p.2)%2 = 0 ∨ (p.1+p.2)%2 = 1 by omega) with a|a <;>
      simp [Full.qX,Full.qY,Full.axis,squareSum,byParity,List.filter_cons,a] at ih ⊢ <;> omega

private theorem vacancy_parity (ts : List Nat) :
    (Full.axis ts).sum%2 = ((byParity id ts 0).length:Int)%2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases hh : t%2 = 0 <;>
      simp [Full.axis,byParity,List.filter_cons,hh] at ih ⊢ <;> omega

/-- The class of 19 rows has original parity j. For integral full
column mean these are odd rows in centred coordinates, and for a
half-integral mean they are even rows. -/
theorem Pair.parity (h : Pair qs j a b) (ok : Legal 75 qs) : (a+b)%2 = j := by
  have e := sum_parity qs
  rw [h.bal.2.1,h.sums.2] at e
  have s := (h.row_sums ok).1
  have p : (Full.rows qs).sum%2 = (vr qs 0:Int)%2 := vacancy_parity _
  have r := h.row
  have t := h.other
  have i := h.idx
  rcases (show j=0 ∨ j=1 by omega) with u|u <;> subst j <;>
    simp only [Nat.reduceSub] at r t <;> omega

end Queen75.Forty
