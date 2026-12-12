import Queen75.Eq19Reduction
import Queen75.FourthCore
import Queen75.FourthLabels

/-!
# Seventeen short labels for each of the two colours

A permutation invariant transfers the regularity of the completed
columns to both independent paired-square applications.
-/
namespace Queen75.Eq19
open Four Large ZI
open Large.Paired (Joint Partial core)
open Radii (signs)
open Imbalance (Symmetric)

def weight (l : List Int) := (l.map (fun z => z*z+(z.natAbs:Int))).sum
def weights : List Int := [4300,5460,6780,8260,9900,11700,13660,15780]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check_reg : ∀ t ∈ Paired.reg,
    weight (template t.1 t.2.1) ∈ weights ∧ 0 ∉ template t.1 t.2.1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem check_all : ∀ t ∈ Paired.table,
    weight (template t.1 t.2.1) ∈ weights →
    t ∈ Paired.reg ∧ t.2.2=[4,8,12,16] := by decide +kernel

private theorem wt_perm {xs ys : List Int} (p : xs.Perm ys) : weight xs = weight ys :=
  Even.perm_sum (p.map _)

private theorem no_zero {xs : List Int} {d : Int} {w v k : List Nat}
    (row : (w,v,k) ∈ Paired.reg) (h : (d::xs).Perm (template w v)) : 0 ∉ xs :=
  fun m => (check_reg _ row).2 (h.subset (List.mem_cons_of_mem _ m))

private theorem force_labels {r v l f g : List Int} {a b : Int}
    (h : Joint r v l) (m : Partial r v f g a b)
    (lf : f.length=10) (lg : g.length=10)
    (weight_ok : weight (r ++ v) ∈ weights) :
    l.Perm (0 :: signs [4,8,12,16]) ∧ core ⊆ f ∧ core ⊆ g := by
  obtain ⟨w,u,k,row,pr,pv,pl⟩ := h.cases
  have t : weight (template w u) ∈ weights := by
    unfold template
    rwa [← wt_perm (pr.append pv)]
  obtain ⟨c,e⟩ := check_all (w,u,k) row t
  change k = _ at e
  subst k
  have cp : Partial (signs w) (signs u) f g a b :=
    ⟨fun _ hx _ hy => m.first _ (pr.symm.subset hx) _ (pv.symm.subset hy),
      fun _ hx _ hy => m.second _ (pv.symm.subset hx) _ (pr.symm.subset hy)⟩
  exact ⟨pl,cp.force_core c lf lg⟩

private theorem flip {r u l : List Int} (cov : Cover r u l l) (sym : Symmetric l) :
    Cover u r l l := by
  intro y hy x hx
  rcases cov x hx y hy with d|s
  · left
    rw [← Int.neg_sub]
    exact sym _ d
  · exact .inr (by rwa [Int.add_comm])

private theorem neg_perm {r : List Int} (nd : r.Nodup) (sy : Symmetric r) :
    r.Perm (r.map Neg.neg) := by
  apply perm_of_subset nd _ (by simp)
  intro z hz
  exact List.mem_map.mpr ⟨-z,sy _ hz,by simp⟩

private theorem neg_sum (l : List Int) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem size_check {xs r v x : List Int} {d : Int} {w t k : List Nat}
    (row : (w,t,k) ∈ Paired.reg) (h : (d::xs).Perm (template w t))
    (s : xs.sum = -d) (px : xs.Perm (r++x)) (mx : Missing x v)
    (nr : r.Nodup) (nv : v.Nodup) (sr : Symmetric r) (sv : Symmetric v) :
    weight (r ++ v) ∈ weights := by
  obtain ⟨b,pb⟩ := mx
  have perm : (b::xs).Perm (r ++ v) :=
    (px.cons b).trans (List.perm_middle.symm.trans (pb.symm.append_left _))
  have nz : (r++v).Perm ((r++v).map Neg.neg) := by
    rw [List.map_append]
    exact (neg_perm nr sr).append (neg_perm nv sv)
  have n := Even.perm_sum nz
  rw [neg_sum] at n
  have h' := Even.perm_sum perm
  rw [List.sum_cons] at h'
  have eq : b=d := by omega
  subst b
  rw [← wt_perm perm,wt_perm h]
  exact (check_reg _ row).1

def Core (qs : List Cell) (i : Nat) (p q : Int) :=
  kernelLabels ⊆ diff qs i p q ∧ kernelLabels ⊆ plus qs i p q

private theorem combine {l s d : List Int} (p : d.Perm (0 :: signs [4,8,12,16]))
    (j : core ⊆ s) (x : d ⊆ l) (y : s ⊆ l) : kernelLabels ⊆ l := by
  have h : ∀ z ∈ kernelLabels, z ∈ 0 :: signs [4,8,12,16] ∨ z ∈ core := by decide +kernel
  intro z hz
  exact (h _ hz).elim (fun m => x (p.symm.subset m)) (fun m => y (j m))

variable {qs : List Cell} {i a b : Nat} {p q d : Int}

private theorem dsub : sub (diffs (tint qs i) a b) (q-p) ⊆ diff qs i p q := by
  intro z hz
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_filter.mp (mem_sub.mp hz)).1
  refine List.mem_map.mpr ⟨_,List.mem_map_of_mem hx,?_⟩
  simp only [Spacing.move,Spacing.shift]
  omega

private theorem ssub : sub (sums (tint qs i) a b) (q+p) ⊆ plus qs i p q := by
  intro z hz
  obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_filter.mp (mem_sub.mp hz)).1
  refine List.mem_map.mpr ⟨_,List.mem_map_of_mem hx,?_⟩
  simp only [Spacing.move,Spacing.shift]
  omega


theorem Pair.core_labels (h : Board qs) (v : Pair qs i a b)
    (hp : 10*p = (R qs i a).sum) (hq : 10*q = (U qs 1 b).sum)
    (pi : p%2=i) {ws vs ks : List Nat} (row : (ws,vs,ks) ∈ Paired.reg)
    (ph : (d::xAxis qs i p).Perm (template ws vs))
    (sd : (xAxis qs i p).sum = -d) : Core qs i p q := by
  have cv : GridCovered (cols qs i) (rows qs 1) (tint qs i) := h.grid i 1
  have c := axis_cover (piece_cover cv a b)
  have c' := axis_cover (piece_cover cv (a+2) (b+2))
  have f := axis_cover (piece_cover cv a (b+2))
  have f' := axis_cover (piece_cover cv (a+2) b)
  obtain ⟨dd,ss,dd',ss'⟩ := opposite_labels (tint qs i) a b
  rw [dd,ss] at c'
  rw [dd',ss'] at f'
  have px : (xAxis qs i p).Perm (sub (R qs i a) p ++ sub (X qs i a) p) :=
    halves _ i a v.hx.ax p
  have nx : (X qs i a).Nodup := R_nd _ _ _
  have ny : (Y qs 1 b).Nodup := U_nd _ _ _
  have rx : (sub (R qs i a) p).length=10 := by simp [sub,v.x]
  have ry : (sub (U qs 1 b) q).length=10 := by simp [sub,v.y]
  have lx : (sub (X qs i a) p).length=9 := by simp [sub,v.u]
  have ly : (sub (Y qs 1 b) q).length=9 := by simp [sub,v.v]
  have par : (p-a)%4 = 0 ∨ (p-a)%4 = 2 := by have := v.hx.ax; omega
  have bx := h.group i 1 (by omega) (by decide)
  have fb := four_bounds v.hx.ax v.hy.ax rfl (h.size ((i+1)%2) (by omega))
    (by omega) cv
  have total : (diffs (tint qs i) a b).length + (diffs (tint qs i) a (b+2)).length = 19 :=
    fb.differences
  have total' : (sums (tint qs i) a b).length + (sums (tint qs i) a (b+2)).length = 19 :=
    fb.sums
  rcases v.labels with ⟨dl,sl⟩ | ⟨dl,sl⟩
  · obtain ⟨p',q',g⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
      v.x v.y (.inr v.x) (v.y.trans v.x.symm) dl sl (axis_parity _ _) (axis_parity _ _) c c
    have := g.xMean
    have := g.yMean
    have ep : p'=p := by omega
    have eq : q'=q := by omega
    subst p' q'
    have l : (sub (diffs (tint qs i) a b) (q-p)).length=9 := by simp [sub,dl]
    have nr := sub_nd g.xNodup p
    have agree := (centred_square nr (sub_nd g.yNodup q) (shifted_cover g c)
      (by omega) (by omega) g.xSymm g.ySymm g.symmetric).1
    have ww : Cover (sub (R qs i a) p) (sub (R qs i a) p)
        (sub (diffs (tint qs i) a b) (q-p)) (sub (diffs (tint qs i) a b) (q-p)) :=
      fun x hx y hy => shifted_cover g c x hx y (agree.subset hy)
    rcases fill_minor (sub_nd nx p) (sub_nd ny q) lx ly l g.symmetric g.centre
        (shifted_cover g c') with ⟨z,_,_⟩|⟨_,_,t,nt,st,lt,mx,my,tt⟩
    · exact False.elim (no_zero row ph (px.symm.subset
        (List.mem_append.mpr (.inr (z.symm.subset g.centre)))))
    have j := Large.joint g.xNodup nt (sub_nd g.dNodup _) g.xSymm st g.symmetric
      v.x lt l ww tt mx par
    have check := size_check row ph sd px mx nr nt g.xSymm st
    obtain ⟨u,hu⟩ := mx
    obtain ⟨w,hw⟩ := my
    have pt : Partial (sub (R qs i a) p) t (sub (diffs (tint qs i) a (b+2)) (q-p))
        (sub (sums (tint qs i) a (b+2)) (q+p)) u w := by
      constructor
      · intro x hx y hy
        rcases List.mem_cons.mp (hw.subset hy) with m|m
        · exact .inl m
        exact .inr (translate_cover f p q x hx y m)
      · intro x hx y hy
        rcases List.mem_cons.mp (hu.subset hx) with m|m
        · exact .inl m
        exact .inr (.inr (translate_cover f' p q x m y (agree.subset hy)))
    obtain ⟨perm,kd,ks⟩ := force_labels j pt
      (by rw [sub,List.length_map]; omega) (by rw [sub,List.length_map]; omega) check
    exact ⟨combine perm kd dsub dsub,combine (g.agree.symm.trans perm) ks ssub ssub⟩
  · obtain ⟨p',q',g⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
      v.x v.y (.inl v.u) (v.v.trans v.u.symm) dl sl (axis_parity _ _) (axis_parity _ _) f f'
    have := g.xMean
    have := g.yMean
    have ep : p'=p := by omega
    have eq : q'=q := by omega
    subst p' q'
    have l : (sub (diffs (tint qs i) a (b+2)) (q-p)).length=9 := by simp [sub,dl]
    have nr := sub_nd g.xNodup p
    have nu := sub_nd g.yNodup q
    obtain ⟨my,ww,_⟩ := fill_rectangle nr (sub_nd ny q) rx ly l g.xSymm g.symmetric
      (shifted_cover g f)
    obtain ⟨mx,tt,_⟩ := fill_rectangle nu (sub_nd nx p) ry lx l g.ySymm g.symmetric
      (flip (shifted_cover g f') g.symmetric)
    have j := Large.joint g.xNodup nu (sub_nd g.dNodup _) g.xSymm g.ySymm g.symmetric
      v.x ry l ww tt mx par
    have check := size_check row ph sd px mx nr nu g.xSymm g.ySymm
    obtain ⟨u,hu⟩ := mx
    obtain ⟨w,hw⟩ := my
    have pt : Partial (sub (R qs i a) p) (sub (U qs 1 b) q)
        (sub (diffs (tint qs i) a b) (q-p)) (sub (sums (tint qs i) a b) (q+p)) u w := by
      constructor
      · intro x hx y hy
        exact .inr (translate_cover c p q x hx y hy)
      · intro x hx y hy
        rcases List.mem_cons.mp (hu.subset hx) with m|m
        · exact .inl m
        rcases List.mem_cons.mp (hw.subset hy) with n|n
        · exact .inr (.inl n)
        exact .inr (.inr (translate_cover c' p q x m y n))
    obtain ⟨perm,kd,ks⟩ := force_labels j pt
      (by rw [sub,List.length_map]; omega) (by rw [sub,List.length_map]; omega) check
    exact ⟨combine perm kd dsub dsub,combine (g.agree.symm.trans perm) ks ssub ssub⟩

end Queen75.Eq19
