import Queen75.BoardResidues
import Queen75.Moments
import Queen75.Reflect

/-!
# The first axis of symmetry in I.6

The centred coordinates are in [-37,37]. The list X is centred once more
at the integer mean of its 20 columns. The other column list C includes
all reflected columns even when their unshifted positions lie off the board.
-/
namespace Queen75.Imbalance
open Queen75.Spacing Queen75.ZI

/-- Transport a diagonal cover from the board to integer coordinates. -/
theorem translate_grid {xs ys : List Nat} {gs : List Cell} (g : GridCovered xs ys gs)
    (a b : Int) : Cover (xs.map (shift a)) (ys.map (shift b))
      (D (gs.map (move a b))) (S (gs.map (move a b))) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨q,hq,hit⟩ := g u hu v hv
  have m : move a b q ∈ gs.map (move a b) := List.mem_map.mpr ⟨q,hq,rfl⟩
  rcases hit with d|s
  · exact Or.inl (List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩)

/-- Remove repetitions before making a cardinality comparison. -/
def distinct : List Int → List Int
  | [] => []
  | z::zs => if z ∈ zs then distinct zs else z :: distinct zs

theorem mem_distinct {x : Int} {l : List Int} : x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h' => h'.elim (fun he => he.symm ▸ h) id⟩
    · rw [List.mem_cons,ih,List.mem_cons]

theorem nd_distinct (l : List Int) : (distinct l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons z zs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun ht => h (mem_distinct.mp ht),ih⟩

theorem nd_min {l : List Int} (h : l.length ≤ (distinct l).length) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons z zs ih =>
    rw [List.length_cons,distinct] at h
    split at h
    · have s := size_subset (nd_distinct zs) (fun _ hx => mem_distinct.mp hx : distinct zs ⊆ zs)
      omega
    · rename_i hn
      rw [List.length_cons] at h
      exact List.nodup_cons.mpr ⟨hn,ih (by omega)⟩

/-- In a tight integer grid each label in either direction is distinct. -/
theorem labels_nodup {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (ax : 2 ≤ xs.length) (ay : 2 ≤ ys.length)
    (cov : Cover xs ys ds ss) (tight : xs.length+ys.length = ds.length+ss.length+2) :
    ds.Nodup ∧ ss.Nodup := by
  have cx : Cover xs ys (distinct ds) ss :=
    fun x hx y hy => (cov x hx y hy).imp mem_distinct.mpr id
  have cy : Cover xs ys ds (distinct ss) :=
    fun x hx y hy => (cov x hx y hy).imp id mem_distinct.mpr
  have := two_directions nx ny ax ay cx
  have := two_directions nx ny ax ay cy
  exact ⟨nd_min (by omega),nd_min (by omega)⟩

def Symmetric (l : List Int) := ∀ z ∈ l, -z ∈ l

def mirror (l : List Int) := distinct (l ++ l.map Neg.neg)

theorem mem_mirror {z : Int} {l : List Int} :
    z ∈ mirror l ↔ z ∈ l ∨ -z ∈ l := by
  rw [mirror,mem_distinct,List.mem_append]
  have eq : z ∈ l.map Neg.neg ↔ -z ∈ l := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      simpa using hx
    · intro h
      exact List.mem_map.mpr ⟨-z,h,by simp⟩
  rw [eq]

theorem mirror_symm (l : List Int) : Symmetric (mirror l) := by
  intro z hz
  rw [mem_mirror,Int.neg_neg]
  exact (mem_mirror.mp hz).symm

theorem mirror_cover {xs ys ds : List Int} (h : Cover xs ys ds ds) :
    Cover (mirror xs) ys ds ds := by
  intro x hx y hy
  rcases mem_mirror.mp hx with h₁ | h₂
  · exact h x h₁ y hy
  · simpa only [Int.sub_neg,← Int.sub_eq_add_neg] using (h (-x) h₂ y hy).symm

theorem symmetric_even {xs : List Int} (nd : xs.Nodup) (symm : Symmetric xs)
    (nz : 0 ∉ xs) : xs.length%2 = 0 := by
  let p := fun z : Int => decide (0 < z)
  let pos := xs.filter p
  let neg := xs.filter (fun z => !p z)
  have ab : pos.map Neg.neg ⊆ neg := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    simp only [p,decide_eq_true_eq] at hp
    exact List.mem_filter.mpr ⟨symm _ hm,by simp [p]; omega⟩
  have ba : neg.map Neg.neg ⊆ pos := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    have hn : x≠0 := fun h => nz (h ▸ hm)
    simp [p] at hp
    exact List.mem_filter.mpr ⟨symm _ hm,by simp [p]; omega⟩
  have neg_nd (l : List Int) (h : l.Nodup) : (l.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h.imp (by intro x y hxy; change -x ≠ -y; omega)
  have ha := size_subset (neg_nd pos (nd.sublist List.filter_sublist)) ab
  have hb := size_subset (neg_nd neg (nd.sublist List.filter_sublist)) ba
  rw [List.length_map] at ha hb
  have h : pos.length + neg.length = xs.length := length_partition xs p
  omega

theorem symmetric_no_zero {xs : List Int} (nd : xs.Nodup) (symm : Symmetric xs)
    (ev : xs.length%2 = 0) : 0 ∉ xs := by
  intro h
  have s : Symmetric (xs.erase 0) := by
    intro z hz
    have hn : z≠0 := by intro he; exact nd.not_mem_erase (he ▸ hz)
    exact (List.mem_erase_of_ne (show -z ≠ 0 by omega)).mpr
      (symm _ (List.erase_subset hz))
  have e := symmetric_even (nd.erase 0) s nd.not_mem_erase
  rw [List.length_erase_of_mem h] at e
  have := List.length_pos_of_mem h
  omega

def X (qs : List Cell) (a : Int) := (linesOf (qs.map Prod.fst) 1).map (shift (37+a))
def Y0 (qs : List Cell) := (linesOf (qs.map Prod.snd) 1).map (shift 37)
def C0 (qs : List Cell) (a : Int) := (linesOf (qs.map Prod.fst) 0).map (shift (37+a))
def C (qs : List Cell) (a : Int) := mirror (C0 qs a)
def D0 (qs : List Cell) := (linesOf (qs.map Prod.snd) 0).map (shift 37)
def group (qs : List Cell) (a : Int) := (colour qs 0).map (move (37+a) 37)
def L (qs : List Cell) (a : Int) := D (group qs a)

theorem line_nd (ts : List Nat) (i : Nat) : (linesOf ts i).Nodup :=
  (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist

theorem shifted_nd (ts : List Nat) (i : Nat) (a : Int) :
    ((linesOf ts i).map (shift a)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact (line_nd ts i).imp (by intro x y hxy; unfold shift; omega)

theorem shifted_range {ts : List Nat} {i : Nat} {a z : Int}
    (h : z ∈ (linesOf ts i).map (shift a)) :
    0 ≤ z+a ∧ z+a ≤ 74 ∧ (z+a)%2 = i := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hu
  have := (vacant_mem.mp h₁).1
  change (u%2 == i) = true at h₂
  have := beq_iff_eq.mp h₂
  unfold shift
  omega

private theorem reflection_x {qs : List Cell} {a : Int}
    (h : Reflection (X qs 0) (L qs 0) (S (group qs 0)) (2*a)) :
    Symmetric (X qs a) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hp : shift (37+0) i ∈ X qs 0 := List.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (h.2.1 _ hp)
  exact List.mem_map.mpr ⟨j,hj,by unfold shift at *; omega⟩

private theorem reflection_labels {qs : List Cell} {a : Int}
    (h : Reflection (X qs 0) (L qs 0) (S (group qs 0)) (2*a)) :
    ∀ z : Int, z ∈ L qs a ↔ z ∈ S (group qs a) := by
  intro z
  have hd : z ∈ L qs a ↔ z-a ∈ L qs 0 := by
    simp only [L,D,group,List.map_map,Function.comp_def,move,shift,List.mem_map]
    constructor <;> rintro ⟨q,hq,he⟩ <;> exact ⟨q,hq,by omega⟩
  have hs : z ∈ S (group qs a) ↔ z-a+2*a ∈ S (group qs 0) := by
    simp only [S,group,List.map_map,Function.comp_def,move,shift,List.mem_map]
    constructor <;> rintro ⟨q,hq,he⟩ <;> exact ⟨q,hq,by omega⟩
  rw [hd,hs]
  exact h.2.2 _

private theorem shift_sum (xs : List Nat) (a : Int) :
    (xs.map (shift a)).sum = Interp.Xs xs - (xs.length:Int)*a := by
  induction xs with
  | nil => simp [Interp.Xs]
  | cons t xs ih =>
    simp only [Interp.Xs,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,shift] at ih ⊢
    omega

private theorem group_sum (gs : List Cell) (a : Int) :
    (D (gs.map (move (37+a) 37))).sum =
      Interp.V gs - Interp.U gs + (gs.length:Int)*a := by
  induction gs with
  | nil => simp [D,Interp.V,Interp.U]
  | cons q gs ih =>
    simp only [D,Interp.V,Interp.U,List.map_cons,List.sum_cons,List.length_cons,
      Int.ofNat_succ,Int.add_mul,Int.one_mul,move,shift] at ih ⊢
    omega

private theorem mean_L {qs : List Cell} {a : Int} (dom : Dominates 75 qs)
    (hx : vc qs 1 = 20) (hy : vr qs 1 = 18) (hl : (colour qs 0).length = 18)
    (hm : 20*a = (X qs 0).sum) : (L qs a).sum = (Y0 qs).sum := by
  let xs := linesOf (qs.map Prod.fst) 1
  let ys := linesOf (qs.map Prod.snd) 1
  change xs.length = 20 at hx
  change ys.length = 18 at hy
  have h : GridCovered xs ys (colour qs 0) := subgrid_colour (vacancy_grid dom) 1 1
  have u := Interp.mean_even (xs:=xs) (ys:=ys) (line_nd _ _) (line_nd _ _) h
    (by omega) (by omega) (by omega) (by omega)
  have v := Interp.mean_even (xs:=ys) (ys:=xs) (line_nd _ _) (line_nd _ _) (Interp.swap_grid h)
    (by omega) (by omega) (by rw [List.length_map]; omega) (by omega)
  have ve : Interp.U ((colour qs 0).map Prod.swap) = Interp.V (colour qs 0) := by
    simp [Interp.U,Interp.V,Function.comp_def]
  rw [ve,List.length_map,hl,hy] at v
  rw [hl,hx] at u
  change 20*a = (xs.map (shift (37+0))).sum at hm
  rw [shift_sum,hx] at hm
  change (D ((colour qs 0).map (move (37+a) 37))).sum = (ys.map (shift 37)).sum
  rw [group_sum,shift_sum,hl,hy]
  norm_cast at *
  omega

/-- The integer data at the start of I.6.1. The axis a and the row
    coordinates are measured from the centre of the board. -/
structure FirstAxis (qs : List Cell) (a : Int) : Prop where
  profile : Exceptional18 qs
  orient : vc qs 1 = 20
  mean : 20*a = (X qs 0).sum
  bound : -36 ≤ a ∧ a ≤ 36
  reflected : Reflection (X qs 0) (L qs 0) (S (group qs 0)) (2*a)
  xLen : (X qs a).length = 20
  yLen : (Y0 qs).length = 18
  cOrig : 17 ≤ (C0 qs a).length ∧ (C0 qs a).length ≤ 18
  cLen : (C qs a).length = 18
  dLen : 19 ≤ (D0 qs).length ∧ (D0 qs).length ≤ 20
  lLen : (L qs a).length = 18
  nx : (X qs a).Nodup
  ny : (Y0 qs).Nodup
  nc : (C qs a).Nodup
  nd : (D0 qs).Nodup
  nl : (L qs a).Nodup
  ns : (S (group qs a)).Nodup
  xSym : Symmetric (X qs a)
  cSym : Symmetric (C qs a)
  xNZ : 0 ∉ X qs a
  cNZ : 0 ∉ C qs a
  xBound : ∀ x ∈ X qs a, -36 ≤ x ∧ x ≤ 36
  px : ∀ x ∈ X qs a, x%2 = a%2
  py : ∀ y ∈ Y0 qs, y%2 = 0
  pc : ∀ x ∈ C qs a, x%2 ≠ a%2
  pd : ∀ y ∈ D0 qs, y%2 = 1
  pl : ∀ z ∈ L qs a, z%2 = a%2
  same : ∀ z : Int, z ∈ L qs a ↔ z ∈ S (group qs a)
  sum : (L qs a).sum = (Y0 qs).sum
  xy : Cover (X qs a) (Y0 qs) (L qs a) (L qs a)
  cd : Cover (C qs a) (D0 qs) (L qs a) (L qs a)

private theorem same_cover {qs : List Cell} {a : Int}
    (same : ∀ z : Int, z ∈ L qs a ↔ z ∈ S (group qs a))
    {xs ys : List Int} (h : Cover xs ys (L qs a) (S (group qs a))) :
    Cover xs ys (L qs a) (L qs a) :=
  fun x hx y hy => (h x hx y hy).imp id (same _).mpr

private theorem mirror_size {cs ds ls : List Int}
    (nc : cs.Nodup) (nd : ds.Nodup) (lc : 17 ≤ cs.length)
    (ld : 19 ≤ ds.length) (ll : ls.length = 18)
    (cov : Cover (mirror cs) ds ls ls) :
    0 ∉ mirror cs ∧ (mirror cs).length = 18 := by
  have nz : 0 ∉ mirror cs := by
    intro hz
    have sub : ds ⊆ ls := by
      intro y hy
      simpa using cov 0 hz y hy
    have := size_subset nd sub
    omega
  have nm : (mirror cs).Nodup := nd_distinct _
  have h0 := symmetric_even nm (mirror_symm cs) nz
  have h1 := size_subset nc (show cs ⊆ mirror cs from
    fun _ hx => mem_mirror.mpr (.inl hx))
  have h2 := two_directions nm nd (by omega) (by omega) cov
  exact ⟨nz,by omega⟩

private theorem symmetric_bounds {qs : List Cell} {a : Int} (h : Symmetric (X qs a))
    (x : Int) (hx : x ∈ X qs a) : (-36 ≤ a ∧ a ≤ 36) ∧ (-36 ≤ x ∧ x ≤ 36) := by
  have := shifted_range hx
  have := shifted_range (h _ hx)
  omega

private theorem label_parity {qs : List Cell} {a : Int} (z : Int) (hz : z ∈ L qs a) :
    z%2 = a%2 := by
  simp only [L,D,group,List.map_map,Function.comp_def,move,shift,List.mem_map] at hz
  obtain ⟨q,hq,he⟩ := hz
  have h := (List.mem_filter.mp hq).2
  simp only [squareSum,beq_iff_eq] at h
  omega

/-- Part I.6 through the first reflection. Legal board coordinates and
    the number of queens have already entered the profile reduction.
    Only domination, the profile, and its orientation are used here. -/
theorem first_axis {qs : List Cell} (dom : Dominates 75 qs)
    (profile : Exceptional18 qs) (orient : vc qs 1 = 20) :
    ∃ a : Int, FirstAxis qs a := by
  have hprofile := profile
  obtain ⟨hl,_,_,_,hcase⟩ := profile
  change (colour qs 0).length = 18 at hl
  have cases' : vr qs 1 = 18 ∧ 17 ≤ vc qs 0 ∧ vc qs 0 ≤ 18 ∧
      19 ≤ vr qs 0 ∧ vr qs 0 ≤ 20 := by omega
  obtain ⟨hy,hc0,hc1,hd0,hd1⟩ := cases'
  have lx (a : Int) : (X qs a).length = 20 := by rw [X,List.length_map]; exact orient
  have ly : (Y0 qs).length = 18 := by rw [Y0,List.length_map]; exact hy
  have ll (a : Int) : (L qs a).length = 18 := by simp [L,D,group,hl]
  have ls (a : Int) : (S (group qs a)).length = 18 := by simp [S,group,hl]
  have nx (a : Int) : (X qs a).Nodup := shifted_nd _ _ _
  have ny : (Y0 qs).Nodup := shifted_nd _ _ _
  have cov (a : Int) : Cover (X qs a) (Y0 qs) (L qs a) (S (group qs a)) :=
    translate_grid (subgrid_colour (vacancy_grid dom) 1 1) _ _
  obtain ⟨h,r⟩ := reflect (nx 0) ny (cov 0) (by rw [ll,ls])
    (by rw [ll,lx,ly]; exact .inl ⟨.inl rfl,rfl,.inl rfl⟩)
  have par : ∀ x ∈ X qs 0, ∀ y ∈ X qs 0, x%2 = y%2 := by
    intro x hx y hy'
    have := shifted_range hx
    have := shifted_range hy'
    omega
  obtain ⟨a,ha,hm⟩ := r.integral (by rw [lx]; decide) par
  subst h
  rw [lx] at hm
  change 20*a = (X qs 0).sum at hm
  have sx := reflection_x r
  have same := reflection_labels r
  have la : 17 ≤ (C0 qs a).length ∧ (C0 qs a).length ≤ 18 := by
    rw [C0,List.length_map]; exact ⟨hc0,hc1⟩
  have ld : 19 ≤ (D0 qs).length ∧ (D0 qs).length ≤ 20 := by
    rw [D0,List.length_map]; exact ⟨hd0,hd1⟩
  have na : (C0 qs a).Nodup := shifted_nd _ _ _
  have nd : (D0 qs).Nodup := shifted_nd _ _ _
  have alt : Cover (C0 qs a) (D0 qs) (L qs a) (S (group qs a)) :=
    translate_grid (subgrid_colour (vacancy_grid dom) 0 0) _ _
  have cd := mirror_cover (same_cover same alt)
  obtain ⟨nz,lc⟩ := mirror_size na nd la.1 ld.1 (ll a) cd
  obtain ⟨nl,ns⟩ := labels_nodup (nx a) ny (by rw [lx]; decide) (by omega) (cov a)
    (by rw [lx,ly,ll,ls])
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (X qs a) (List.length_pos_iff.mp
    (by rw [lx]; decide))
  refine ⟨a,hprofile,orient,hm,(symmetric_bounds sx x hx).1,r,lx a,ly,la,lc,ld,ll a,
    nx a,ny,nd_distinct _,nd,nl,ns,sx,mirror_symm _,symmetric_no_zero (nx a) sx
    (by rw [lx]),nz,fun z hz => (symmetric_bounds sx z hz).2,
    ?_,?_,?_,?_,label_parity,same,mean_L dom orient hy hl hm,same_cover same (cov a),cd⟩
  · intro z hz; have := shifted_range hz; omega
  · intro z hz; have := shifted_range hz; omega
  · intro z hz
    rcases mem_mirror.mp hz with hz|hz <;> have := shifted_range hz <;> omega
  · intro z hz; have := shifted_range hz; omega

private theorem swap_profile {qs : List Cell} (h : Exceptional18 qs) :
    Exceptional18 (qs.map Prod.swap) := by
  have swap_colour (i : Nat) :
      (byParity squareSum (qs.map Prod.swap) i).length =
      (byParity squareSum qs i).length := by
    simp only [byParity,List.filter_map,List.length_map,Function.comp_def,squareSum,
      Prod.fst_swap,Prod.snd_swap,Nat.add_comm]
  have swap_group (i j : Nat) :
      (cellGroup (qs.map Prod.swap) i j).length = (cellGroup qs j i).length := by
    simp only [cellGroup,List.filter_map,List.length_map,Function.comp_def,
      Prod.fst_swap,Prod.snd_swap,Bool.and_comm]
  have swap_c (i : Nat) : vc (qs.map Prod.swap) i = vr qs i := by
    simp [vc,vr,Function.comp_def]
  have swap_r (i : Nat) : vr (qs.map Prod.swap) i = vc qs i := by
    simp [vc,vr,Function.comp_def]
  unfold Exceptional18 at *
  simp only [swap_colour,swap_group,swap_c,swap_r]
  omega

/-- Board-level form for either orientation of the exceptional profile. -/
theorem orient_exceptional {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (len : qs.length = 38) (h : Exceptional18 qs) :
    ∃ ts a, (ts = qs ∨ ts = qs.map Prod.swap) ∧ Legal 75 ts ∧ Dominates 75 ts ∧
      ts.length = 38 ∧ FirstAxis ts a := by
  by_cases hx : vc qs 1 = 20
  · obtain ⟨a,ha⟩ := first_axis dom h hx
    exact ⟨qs,a,.inl rfl,ok,dom,len,ha⟩
  have hs : vc (qs.map Prod.swap) 1 = 20 := by
    have hy : vr qs 1 = 20 := by unfold Exceptional18 at h; omega
    simpa [vc,vr,Function.comp_def] using hy
  have ds : Dominates 75 (qs.map Prod.swap) := by
    intro p hp
    obtain ⟨q,hq,ha⟩ := dom p.swap hp.symm
    refine ⟨q.swap,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    simp only [Attacks,Prod.fst_swap,Prod.snd_swap] at ha ⊢
    omega
  obtain ⟨a,ha⟩ := first_axis ds (swap_profile h) hs
  refine ⟨_,a,.inr rfl,⟨?_,?_⟩,ds,by simp [len],ha⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} ne he => ne (Prod.swap_inj.mp he)) ok.1)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (ok.2 q hq).symm

end Queen75.Imbalance
