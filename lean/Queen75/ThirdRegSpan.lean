import Queen75.ThirdRowsDef
import Queen75.ThirdEvenSupports

/-!
# Recovering the nineteen rows of a regular chain

The endpoint argument of Rect39Span works on the common-label
rectangle alone. In the narrow case, shift the rows into the interval
[1-A,A-1]. At even spacing the largest eighteen squares are exactly
those of fullRows A 1. Losing even one of them would contradict
the order-two coefficient identity.
-/
namespace Queen75.Third.Reg
open Queen75.Imbalance Queen75.ZI Queen75.BoardReflection
open Queen75.Even (sq perm_sum)
set_option maxHeartbeats 2000000

private theorem same_size {xs ys : List Int} (nx : xs.Nodup)
    (sub : xs ⊆ ys) (hl : xs.length = ys.length) : xs.Perm ys := by
  obtain ⟨r,q⟩ := Even.extraction xs ys nx sub
  have l := q.length_eq
  rw [List.length_append] at l
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hr,List.append_nil] at q
  exact q.symm

private theorem maximum {xs : List Int} (p : 0 < xs.length) :
    ∃ a, a ∈ xs ∧ ∀ x ∈ xs, x ≤ a := by
  induction xs with
  | nil => simp at p
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,by simp⟩
    obtain ⟨a,ha,hb⟩ := ih (List.length_pos_iff.mpr h)
    by_cases he : x ≤ a
    · refine ⟨a,List.mem_cons_of_mem _ ha,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact he
      · exact hb z hz
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Int.le_refl _
      · have := hb z hz; omega


private theorem double {xs hs : List Int} (n : xs.Nodup) {y : Int}
    (c : ∀ x ∈ xs, y-x ∈ hs ∨ y+x ∈ hs) : xs.length ≤ hs.length + hs.length := by
  have sub : xs ⊆ hs.map (fun h => y-h) ++ hs.map (fun h => h-y) := by
    intro x hx
    rcases c x hx with m|m
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,by omega⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,m,by omega⟩))
  simpa only [List.length_append,List.length_map] using size_subset n sub

structure Common (X Y H : List Int) : Prop where
  nx : X.Nodup
  ny : Y.Nodup
  nh : H.Nodup
  lx : X.length = 20
  ly : Y.length = 19
  lh : H.length = 19
  xx : Symmetric X
  sx : X.sum = 0
  xy : Cover X Y H H

variable {X Y H : List Int}

private theorem wide (g : Common X Y H) {a b m : Int}
    (ma : a ∈ Y) (mb : b ∈ Y) (ym : ∀ y ∈ Y, a ≤ y ∧ y ≤ b)
    (mm : m ∈ X) (xm : ∀ x ∈ X, -m ≤ x ∧ x ≤ m) (w : 2*m ≤ b-a) :
    ∃ h ∈ X, X.Perm (h :: Y.map (·-(a+m))) := by
  let p := fun l => decide (l-a ∈ X)
  let q := fun l => decide (l-b ∈ X)
  let L := H.filter p
  let M := H.filter q
  let N := H.filter (fun l => !p l)
  have touch (y : Int) (hy : y ∈ Y) :
      10 ≤ (H.filter (fun l => decide (l-y ∈ X))).length := by
    have e := double (hs:=H.filter (fun l => decide (l-y ∈ X))) g.nx (y:=y) (by
      intro x hx
      rcases g.xy x hx y hy with h|h
      · exact .inl (List.mem_filter.mpr ⟨h,decide_eq_true (by
          rw [show y-x-y= -x by omega]; exact g.xx _ hx)⟩)
      · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true (by
          rw [show y+x-y=x by omega]; exact hx)⟩))
    rw [g.lx] at e
    omega
  have la : 10 ≤ L.length := touch a ma
  have lb : 10 ≤ M.length := touch b mb
  have l : (L ++ N).Perm H := List.filter_append_perm p H
  have len := l.length_eq
  rw [List.length_append,g.lh] at len
  have sub : M ⊆ (a+m)::N := by
    intro z hz
    obtain ⟨hz,hb⟩ := List.mem_filter.mp hz
    have hm : z-b ∈ X := of_decide_eq_true hb
    by_cases u : z-a ∈ X
    · have := xm _ u
      have := xm _ hm
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz,by simp [p,u]⟩)
  have nd : M.Nodup := g.nh.sublist List.filter_sublist
  have := size_subset nd sub
  rw [List.length_cons] at this
  have pm := same_size nd sub (by rw [List.length_cons]; omega)
  have mid : a+m-b ∈ X := of_decide_eq_true
    (List.mem_filter.mp (show a+m ∈ M from pm.symm.subset List.mem_cons_self)).2
  have := xm _ mid
  have eq : b=a+2*m := by omega
  have both (z : Int) (hz : z ∈ H) : z-a ∈ X ∨ z-b ∈ X := by
    rcases List.mem_append.mp (l.symm.subset hz) with t|t
    · exact .inl (of_decide_eq_true (List.mem_filter.mp t).2)
    · have zz : z ∈ M := pm.symm.subset (List.mem_cons_of_mem _ t)
      exact .inr (of_decide_eq_true (List.mem_filter.mp zz).2)
  have sy : Y.map (·-(a+m)) ⊆ X := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have := ym _ hy
    rcases g.xy m mm y hy with h|h
    · rcases both _ h with d|d
      · rwa [show y-(a+m)=y-m-a by omega]
      · have := xm _ d
        rwa [show y-(a+m)=m by omega]
    · rcases both _ h with d|d
      · have := xm _ d
        rw [show y-(a+m)= -m by omega]
        exact g.xx _ mm
      · rwa [show y-(a+m)=y+m-b by omega]
  have ny : (Y.map (·-(a+m))).Nodup := by
    rw [List.Nodup,List.pairwise_map]; exact g.ny.imp (by intros; omega)
  obtain ⟨r,pr⟩ := Even.extraction _ _ ny sy
  have len := pr.length_eq
  rw [g.lx,List.length_append,List.length_map,g.ly] at len
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp (show r.length=1 by omega)
  have ph : X.Perm (h :: Y.map (·-(a+m))) := pr.trans List.perm_append_comm
  exact ⟨h,ph.symm.subset List.mem_cons_self,ph⟩

private theorem narrow (g : Common X Y H) {a b m : Int}
    (ma : a ∈ Y) (mb : b ∈ Y) (ym : ∀ y ∈ Y, a ≤ y ∧ y ≤ b)
    (mm : m ∈ X) (xm : ∀ x ∈ X, -m ≤ x ∧ x ≤ m) (mp : 0 < m) (w : b-a < 2*m) :
    H.sum-Y.sum=m ∨ H.sum-Y.sum= -m := by
  let p := fun y => decide (y-m ∈ H)
  let L := Y.filter p
  let R' := Y.filter (fun y => !p y)
  let D := L.map (·+ -m)
  let S := R'.map (·+m)
  have split : (L ++ R').Perm Y := List.filter_append_perm p Y
  have n := split.symm.nodup g.ny
  obtain ⟨nl,nr,_⟩ := List.pairwise_append.mp n
  have lo (z : Int) (hz : z ∈ D) : z ∈ H ∧ z < a+m := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hy' := List.mem_filter.mp hy
    have := ym _ hy'.1
    exact ⟨of_decide_eq_true hy'.2,by omega⟩
  have hi (z : Int) (hz : z ∈ S) : z ∈ H ∧ b-m < z := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hy' := List.mem_filter.mp hy
    have := ym _ hy'.1
    exact ⟨(g.xy _ mm _ hy'.1).resolve_left (by simpa [p] using hy'.2),by omega⟩
  have sep : (D ++ S).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]; exact nl.imp (by intros; omega)
    · rw [List.pairwise_map]; exact nr.imp (by intros; omega)
    · intro x hx y hy e
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have := ym _ (List.mem_filter.mp hu).1
      have := ym _ (List.mem_filter.mp hv).1
      omega
  have sub : D ++ S ⊆ H := fun z hz =>
    (List.mem_append.mp hz).elim (fun h => (lo z h).1) (fun h => (hi z h).1)
  have l := split.length_eq
  rw [List.length_append,g.ly] at l
  have eq := same_size sep sub (by unfold D S; rw [List.length_append,List.length_map,List.length_map,g.lh,l])
  have low (z : Int) (hz : z ∈ H) (bnd : z < a+m) : z ∈ D := by
    rcases List.mem_append.mp (eq.symm.subset hz) with t|t
    · exact t
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
    have := ym _ (List.mem_filter.mp hu).1
    omega
  have high (z : Int) (hz : z ∈ H) (bnd : b-m < z) : z ∈ S := by
    rcases List.mem_append.mp (eq.symm.subset hz) with t|t
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
      have := ym _ (List.mem_filter.mp hu).1
      omega
    exact t
  let I := (X.erase m).erase (-m)
  have nm : -m ∈ X.erase m := (List.mem_erase_of_ne (by omega)).mpr (g.xx _ mm)
  have ni : I.Nodup := (g.nx.erase m).erase _
  have li : I.length = 18 := by
    unfold I; rw [List.length_erase_of_mem nm,List.length_erase_of_mem mm,g.lx]
  have mid (x : Int) (hx : x ∈ I) : x ∈ X ∧ -m < x ∧ x < m := by
    have hx' := List.mem_of_mem_erase hx
    have h := List.mem_of_mem_erase hx'
    have := xm _ h
    have u : x ≠ m := fun e => g.nx.not_mem_erase (e ▸ hx')
    have v : x ≠ -m := fun e => (g.nx.erase m).not_mem_erase (e ▸ hx)
    exact ⟨h,by omega⟩
  have ld := double ni (hs:=D) (y:=a) (by
    intro x hx
    obtain ⟨h,t,u⟩ := mid x hx
    exact (g.xy x h a ma).imp (fun z => low _ z (by omega)) (fun z => low _ z (by omega)))
  have ls := double ni (hs:=S) (y:=b) (by
    intro x hx
    obtain ⟨h,t,u⟩ := mid x hx
    exact (g.xy x h b mb).imp (fun z => high _ z (by omega)) (fun z => high _ z (by omega)))
  unfold D at ld; rw [li,List.length_map] at ld
  unfold S at ls; rw [li,List.length_map] at ls
  have h := perm_sum eq
  unfold D S at h; rw [Full.join_sum,(Full.sq_translation _ _).1,(Full.sq_translation _ _).1] at h
  have s := (Full.perm_moments split).1
  rcases (show (L.length=9 ∧ R'.length=10) ∨ (L.length=10 ∧ R'.length=9) by omega) with
    ⟨u,t⟩|⟨u,t⟩ <;> rw [u,t] at h <;>
    simp only [show ((9:Nat):Int)=9 by rfl,show ((10:Nat):Int)=10 by rfl] at h <;> omega

private theorem sq_upper {xs : List Int} {r : Int} (_hr : 0 ≤ r)
    (b : ∀ z ∈ xs, -r ≤ z ∧ z ≤ r) : sq xs ≤ (xs.length:Int) * (r*r) := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    have := ih (fun t ht => b _ (List.mem_cons_of_mem _ ht))
    have := b x List.mem_cons_self
    have e : x*x ≤ r*r := by
      by_cases h : 0 ≤ x
      · exact Int.mul_self_le_mul_self h (by omega)
      · simpa only [Int.neg_mul_neg] using Int.mul_self_le_mul_self (a:= -x) (b:=r) (by omega) (by omega)
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul] at *
    omega

private theorem sq_lower {xs : List Int} {r : Int} (hr : 0 ≤ r)
    (b : ∀ z ∈ xs, z ≤ -r ∨ r ≤ z) : (xs.length:Int) * (r*r) ≤ sq xs := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    have := ih (fun t ht => b _ (List.mem_cons_of_mem _ ht))
    have e : r*r ≤ x*x := by
      rcases b x List.mem_cons_self with h|h
      · simpa only [Int.neg_mul_neg] using Int.mul_self_le_mul_self hr (show r ≤ -x by omega)
      · exact Int.mul_self_le_mul_self hr h
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul] at *
    omega

theorem val {A : Int} (b : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) :
    A ∈ [19,21,23,25,27,29,31,33,35,37] := by simp; omega

private theorem sq_chain {A : Int} (b : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) :
    19*sq (fullChain A 1) - 20*A^2 =
      19*sq (fullRows A 1) + 18*((A-19)*(A-19)) := by
  have h := val b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide +kernel

private theorem bounds_chain {A z : Int} (b : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) :
    z ∈ fullRows A 1 ↔ z%2=0 ∧ 1-A ≤ z ∧ z ≤ A-1 ∧ (z ≤ 17-A ∨ A-17 ≤ z) := by
  simp only [fullRows,rowPart,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false]
  omega

private theorem near {A : Int} {ps : List Int} (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (pn : ps.Nodup) (pl : ps.length=19)
    (pb : ∀ z ∈ ps, z%2=0 ∧ 1-A ≤ z ∧ z ≤ A-1)
    (bound : 19*sq (fullRows A 1) + 18*((A-19)*(A-19)) ≤ 19*sq ps) :
    ∃ y : Int, (y = A-19 ∨ y=19-A) ∧ ps.Perm (y::fullRows A 1) := by
  let r := A-19
  let out := ps.filter (fun z => decide (z ∈ fullRows A 1))
  let ins := ps.filter (fun z => !decide (z ∈ fullRows A 1))
  have spl : (out ++ ins).Perm ps := List.filter_append_perm _ _
  have sub : out ⊆ fullRows A 1 :=
    fun _ hz => of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨rest,perm⟩ := Even.extraction out _ (pn.sublist List.filter_sublist) sub
  have len := spl.length_eq
  have lr := perm.length_eq
  rw [List.length_append,pl] at len
  rw [List.length_append,show (fullRows A 1).length=18 by rfl] at lr
  have ep := (Full.perm_moments perm.symm).2
  have es := (Full.perm_moments spl).2
  have il : ∀ z ∈ ins, -r ≤ z ∧ z ≤ r := by
    intro z hz
    obtain ⟨m,n⟩ := List.mem_filter.mp hz
    have := pb _ m
    have ne : z ∉ fullRows A 1 := by simpa using n
    rw [bounds_chain ba] at ne
    unfold r
    omega
  have ou : ∀ z ∈ rest, z ≤ -(r+2) ∨ r+2 ≤ z := by
    intro z hz
    have := (bounds_chain ba).mp (perm.symm.subset (List.mem_append.mpr (.inr hz)))
    unfold r
    omega
  have nil : rest=[] := by
    cases rest with
    | nil => rfl
    | cons y ys =>
      have e : ins.length = (y::ys).length+1 := by omega
      have u := sq_upper (show 0 ≤ r by unfold r; omega) il
      have v := sq_lower (show 0 ≤ r by unfold r; omega)
        (xs:=ys) (fun z hz => by have := ou z (List.mem_cons_of_mem _ hz); omega)
      have vy := sq_lower (show 0 ≤ r+2 by unfold r; omega) (xs:=[y])
        (by intro z hz; simp at hz; subst z; exact ou y List.mem_cons_self)
      rw [show sq (y::ys) = sq [y] + sq ys by simpa using Full.join_sq [y] ys] at ep
      rw [e,List.length_cons,Int.ofNat_succ,Int.ofNat_succ,Int.add_mul,Int.add_mul,
        Int.one_mul] at u
      rw [show (([y].length:Int)) = 1 by rfl,Int.one_mul] at vy
      have b1 : r*r ≤ 18*r := by
        rw [Int.mul_comm 18]; exact Int.mul_le_mul_of_nonneg_left (by unfold r; omega)
          (by unfold r; omega)
      have b2 : (r+2)*(r+2)=r*r+4*r+4 := by int_ring
      change 19*sq (fullRows A 1) + 18*(r*r) ≤ 19*sq ps at bound
      have : 0 ≤ r := by unfold r; omega
      omega
  rw [nil,List.append_nil] at perm
  rw [nil,List.length_nil] at lr
  obtain ⟨y,ey⟩ := List.length_eq_one_iff.mp (show ins.length=1 by omega)
  rw [ey] at spl es
  rw [nil,show sq []=0 by rfl,Int.add_zero] at ep
  have m : y ∈ ins := ey.symm ▸ List.mem_cons_self
  have yb := il _ m
  have yp := (pb _ (List.mem_filter.mp m).1).1
  refine ⟨y,?_,(spl.symm.trans List.perm_append_comm).trans (List.Perm.cons _ perm.symm)⟩
  by_cases e : y = A-19 ∨ y=19-A
  · exact e
  have inside : -(r-2) ≤ y ∧ y ≤ r-2 := by unfold r at *; omega
  have sm := sq_upper (r:=r-2) (xs:=[y]) (by omega)
    (by intro z hz; simp at hz; exact hz.symm ▸ inside)
  rw [show (([y].length:Int)) = 1 by rfl,Int.one_mul] at sm
  have b1 : r*r ≤ 18*r := by
    rw [Int.mul_comm 18]; exact Int.mul_le_mul_of_nonneg_left (by unfold r; omega) (by omega)
  have b2 : (r-2)*(r-2)=r*r-4*r+4 := by int_ring
  change 19*sq (fullRows A 1) + 18*(r*r) ≤ 19*sq ps at bound
  omega

theorem mem_chain {A z : Int} (b : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) :
    z ∈ fullChain A 1 ↔ z%2=1 ∧ -A ≤ z ∧ z ≤ A ∧ (z ≤ 18-A ∨ A-18 ≤ z) := by
  simp only [fullChain,outer,List.mem_append,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false]
  omega

private theorem recover {A : Int} (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (g : Common X Y H) (px : X.Perm (fullChain A 1)) (py : ∀ y ∈ Y, y%2=1) :
    ∃ q h : Int, q%2=0 ∧ X.Perm (h :: Y.map (·-q)) := by
  obtain ⟨b,mb,bx⟩ := maximum (xs:=Y) (by rw [g.ly]; decide)
  obtain ⟨a',ma',ax⟩ := maximum (xs:=Y.map Neg.neg) (by rw [List.length_map,g.ly]; decide)
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ma'
  have ym (y : Int) (hy : y ∈ Y) : a ≤ y ∧ y ≤ b := by
    have := ax _ (List.mem_map_of_mem hy)
    exact ⟨by omega,bx _ hy⟩
  have xm (x : Int) (hx : x ∈ X) : -A ≤ x ∧ x ≤ A := by
    have := (mem_chain ba).mp (px.subset hx)
    omega
  have mm : A ∈ X := px.symm.subset ((mem_chain ba).mpr (by omega))
  have pa := py a ma
  have pb := py b mb
  by_cases wide' : 2*A ≤ b-a
  · obtain ⟨h,_,p⟩ := wide g ma mb ym mm xm wide'
    exact ⟨a+A,h,by omega,p⟩
  have gap := narrow g ma mb ym mm xm (by omega) (by omega)
  let t := 1-a-A
  let ps := Y.map (·+t)
  have pn : ps.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact g.ny.imp (by intros; omega)
  have pl : ps.length=19 := by rw [show ps=Y.map (·+t) by rfl,List.length_map,g.ly]
  have bd (z : Int) (hz : z ∈ ps) : z%2=0 ∧ 1-A ≤ z ∧ z ≤ A-1 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have := ym _ hy
    have := py _ hy
    unfold t
    omega
  have eq := Forty.local_moment g.nx g.ny g.xy g.lx g.ly g.lh g.sx
  have se : (H.sum-Y.sum)^2 = A^2 := by
    rcases gap with h|h <;> rw [h] <;> int_ring
  have sqx : sq X = sq (fullChain A 1) := perm_sum (px.map fun x => x*x)
  rw [sqx,se] at eq
  have tr : 19*sq ps - ps.sum^2 = 19*sq Y - Y.sum^2 := by
    obtain ⟨s,v⟩ := Full.sq_translation Y t
    rw [g.ly,show ((19:Nat):Int)=19 by rfl] at s v
    unfold ps
    rw [s,v]
    int_ring
  have pos : 0 ≤ ps.sum^2 := by
    rw [show (ps.sum)^2=ps.sum*ps.sum by int_ring]
    by_cases p : 0 ≤ ps.sum
    · exact Int.mul_nonneg p p
    · simpa only [Int.neg_mul_neg] using Int.mul_nonneg (show 0 ≤ -ps.sum by omega)
        (show 0 ≤ -ps.sum by omega)
  have sqb := sq_chain ba
  obtain ⟨r,er,p⟩ := near ba pn pl bd (by omega)
  let k : Int := if r=A-19 then 1 else -1
  have ek : (r=A-19 ∧ k=1) ∨ (r=19-A ∧ k= -1) := by unfold k; split <;> omega
  let q := -t-k
  have sub : Y.map (·-q) ⊆ X := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have py' := py y hy
    have := ym y hy
    have m := p.subset (List.mem_map_of_mem (f:=fun z => z+t) hy)
    apply px.symm.subset
    apply (mem_chain ba).mpr
    rw [List.mem_cons,bounds_chain ba] at m
    unfold q
    unfold t at *
    dsimp only at m
    omega
  have nd : (Y.map (·-q)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact g.ny.imp (by intros; omega)
  obtain ⟨rest,pe⟩ := Even.extraction _ _ nd sub
  have le := pe.length_eq
  rw [g.lx,List.length_append,List.length_map,g.ly] at le
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp (show rest.length=1 by omega)
  exact ⟨q,h,by unfold q t; omega,pe.trans List.perm_append_comm⟩

theorem rows {qs : List Cell} {i j : Nat} {a A : Int} (b : Start qs i j a)
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) (px : (Third.X qs i a).Perm (fullChain A 1)) :
    ∃ q h : Int, q%2=0 ∧ (Third.X qs i a).Perm (h :: (Third.Y qs j).map (·-q)) :=
  recover ba (H:=Third.H qs i j a) ⟨b.ax.nd,shifted_nd _ _ _,b.ax.ndD _,b.ax.size,b.yl,
    b.hl,b.ax.sym,b.ax.sum,b.ax.cover _⟩ px yp

end Queen75.Third.Reg
