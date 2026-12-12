import Queen75.Rect39Factors

/-!
# A span estimate for a 20 by 19 common-label cover

Endpoint counting suffices. At span twice the maximum radius, all
labels touch at least one of the two extreme rows. Translating the
rows then embeds them into the column list, and the local quadratic
identity gives the discrepancy without any further sign analysis.
-/
namespace Queen75.Rect39
open Queen75.Imbalance Queen75.ZI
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

variable {X T Y R H J K : List Int}

private theorem wide (g : Grid X T Y R H J K) {a b m : Int}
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

private theorem wide_gap (g : Grid X T Y R H J K) {q h : Int}
    (p : X.Perm (h :: Y.map (·-q))) :
    H.sum-Y.sum=h ∨ H.sum-Y.sum= -h := by
  have s := perm_sum p
  rw [List.sum_cons] at s
  have e : sq X = h*h + sq (Y.map (·-q)) := perm_sum (p.map fun x => x*x)
  have r := Full.sq_translation Y (-q)
  rw [g.ly,show ((19:Nat):Int)=19 by rfl] at r
  simp only [Int.sub_eq_add_neg] at s e
  rw [r.1,g.sx] at s
  rw [r.2] at e
  have sy : Y.sum=19*q-h := by omega
  have eq := Forty.local_moment g.nx g.ny g.xy g.lx g.ly g.lh g.sx
  rw [e,sy] at eq
  have t : -20*((H.sum-(19*q-h)-h)*(H.sum-(19*q-h)+h))=0 := by
    rw [← eq]
    int_ring
  rw [sy]
  simp only [Int.mul_eq_zero] at t
  omega

private theorem narrow (g : Grid X T Y R H J K) {a b m : Int}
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

theorem Grid.discrepancy (g : Grid X T Y R H J K) :
    H.sum-Y.sum ≠ 0 ∧ -37 ≤ H.sum-Y.sum ∧ H.sum-Y.sum ≤ 37 := by
  obtain ⟨m,mm,mx⟩ := maximum (xs:=X) (by rw [g.lx]; decide)
  obtain ⟨b,mb,bx⟩ := maximum (xs:=Y) (by rw [g.ly]; decide)
  obtain ⟨a',ma',ax⟩ := maximum (xs:=Y.map Neg.neg) (by rw [List.length_map,g.ly]; decide)
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ma'
  have ym (y : Int) (hy : y ∈ Y) : a ≤ y ∧ y ≤ b := by
    have := ax _ (List.mem_map_of_mem hy)
    exact ⟨by omega,bx _ hy⟩
  have xm (x : Int) (hx : x ∈ X) : -m ≤ x ∧ x ≤ m := by
    have := mx _ (g.xx _ hx)
    exact ⟨by omega,mx _ hx⟩
  have nz := symmetric_no_zero g.nx g.xx (by rw [g.lx])
  by_cases w : 2*m ≤ b-a
  · obtain ⟨h,hh,ph⟩ := wide g ma mb ym mm xm w
    have := wide_gap g ph
    have := g.bx _ hh
    have : h≠0 := fun e => nz (e ▸ hh)
    omega
  have := g.bx _ mm
  have := xm _ mm
  have : m≠0 := fun e => nz (e ▸ mm)
  have := narrow g ma mb ym mm xm (by omega) (by omega)
  omega

end Queen75.Rect39
