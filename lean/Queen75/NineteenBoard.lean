import Queen75.BoardReflection
import Queen75.RowNineteen
import Queen75.ExSplit
import Queen75.Scaled

/-!
# The two diagonal alphabets of II.2

In the translated frame the signs in the paper are x-y and x+y.
Consequently the row list is the *first* argument of each ZI.Cover.
-/
namespace Queen75.Nineteen
open Queen75.Imbalance Queen75.BoardReflection Queen75.ZI

/-- The finite configuration used in both parity cases of II.2. -/
structure Grid (Z T R K H : List Int) (p : Int) : Prop where
  lp : p = 0 ∨ p = 1
  lz : Z.length = 20
  lt : T.length = 19
  lr : R.length = 18
  lk : K.length = 19
  lh : H.length = 19
  nz : Z.Nodup
  nt : T.Nodup
  nr : R.Nodup
  nk : K.Nodup
  nh : H.Nodup
  sz : Symmetric Z
  sr : Symmetric R
  sk : Symmetric K
  zz0 : 0 ∉ Z
  rr0 : 0 ∉ R
  kk0 : 0 ∈ K
  pz : ∀ z ∈ Z, z%2=p
  pt : ∀ t ∈ T, t%2=1-p
  pr : ∀ r ∈ R, r%2=1-p
  pk : ∀ k ∈ K, k%2=0
  ph : ∀ h ∈ H, h%2=1
  bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37
  bt : ∀ t ∈ T, -55 ≤ t ∧ t ≤ 55
  br : ∀ r ∈ R, -37 ≤ r ∧ r ≤ 37
  bk : ∀ k ∈ K, -74 ≤ k ∧ k ≤ 74
  bh : ∀ h ∈ H, -92 ≤ h ∧ h ≤ 92
  zz : Cover Z Z K K
  tr : Cover R T K K
  tz : Cover Z T H H
  zr : Cover R Z H H
  tm : (mirror T).length ≤ 22
  sumZ : Z.sum = 0
  sumR : R.sum = 0
  sumK : K.sum = 0

def Z (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs i) a
def T (qs : List Cell) (i : Nat) (a : Int) := coords (columns qs (1-i)) a
def R (qs : List Cell) (j : Nat) := coords (rows qs (1-j)) 0
def first (qs : List Cell) (i j : Nat) := groupAt qs i j
def second (qs : List Cell) (i j : Nat) := groupAt qs (1-i) j
def K (qs : List Cell) (i j : Nat) (a : Int) := plus (first qs i j) a 0
def H (qs : List Cell) (i j : Nat) (a : Int) := plus (second qs i j) a 0

structure Board (qs : List Cell) (i j : Nat) (a : Int) : Prop where
  basis : Full.Row39 qs
  ci : i ≤ 1
  rj : j ≤ 1
  x20 : vc qs i = 20
  x19 : vc qs (1-i) = 19
  y20 : vr qs j = 20
  y18 : vr qs (1-j) = 18
  alpha : -18 ≤ a ∧ a ≤ 18
  par : (37+a+i)%2 = 1-(j:Int)
  axes : (Z qs i a).Perm (coords (rows qs j) 0)
  firstLen : (first qs i j).length = 19
  secondLen : (second qs i j).length = 19
  permK : ((diff (first qs i j) a 0).map Neg.neg).Perm (K qs i j a)
  permH : ((diff (second qs i j) a 0).map Neg.neg).Perm (H qs i j a)
  nx : (diff (first qs i j) a 0).Nodup
  mx : (diff (second qs i j) a 0).Nodup
  sx : (coords ((first qs i j).map Prod.fst) a).sum = 0
  sy : (coords ((first qs i j).map Prod.snd) 0).sum = 0
  ty : (coords ((second qs i j).map Prod.snd) 0).sum = 0
  grid : Grid (Z qs i a) (T qs i a) (R qs j) (K qs i j a) (H qs i j a) (1-(j:Int))

private theorem choose_lines {qs : List Cell} (h : Full.Row39 qs) :
    (∃ i, i ≤ 1 ∧ vc qs i = 20 ∧ vc qs (1-i) = 19) ∧
    (∃ j, j ≤ 1 ∧ vr qs j = 20 ∧ vr qs (1-j) = 18) := by
  have nx := h.nx
  have ny := h.ny
  rw [Full.cols,Full.axis,List.length_map] at nx
  rw [Full.rows,Full.axis,List.length_map] at ny
  have tx : vc qs 0+vc qs 1=39 := (parity_lengths id _).trans nx
  have ty : vr qs 0+vr qs 1=38 := (parity_lengths id _).trans ny
  obtain ⟨_,_,_,x0,_,x1,_⟩ := h.bal
  constructor
  · by_cases e : vc qs 0 = 20
    · exact ⟨0,by decide,e,show vc qs 1 = 19 by omega⟩
    · exact ⟨1,by decide,by omega,show vc qs 0 = 19 by omega⟩
  · rcases h.twenty with e|e
    · exact ⟨0,by decide,e,show vr qs 1 = 18 by omega⟩
    · exact ⟨1,by decide,e,show vr qs 0 = 18 by omega⟩

private theorem row_sym {qs : List Cell} (h : Full.Row39 qs) (j : Nat) :
    Symmetric (coords (rows qs j) 0) := by
  intro z hz
  obtain ⟨n,hn,e⟩ := List.mem_map.mp hz
  obtain ⟨hv,hp⟩ := List.mem_filter.mp hn
  have pe : n%2 = j := beq_iff_eq.mp hp
  have hm : (n:Int)-37 ∈ Full.rows qs := List.mem_map.mpr ⟨n,hv,rfl⟩
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp (h.sym _ hm)
  unfold Spacing.shift at e
  have pk : k%2=j := by omega
  exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hk,beq_iff_eq.mpr pk⟩,
    by unfold Spacing.shift; omega⟩

private theorem zero_sum {xs : List Int} (nd : xs.Nodup) (sym : Symmetric xs) :
    xs.sum = 0 := by
  simpa using Full.odd_sum nd sym id (fun _ => rfl)

private theorem coords_sum (xs : List Nat) (a : Int) :
    (coords xs a).sum = Interp.Xs xs - (xs.length:Int)*(37+a) := by
  induction xs with
  | nil => simp [coords,Interp.Xs]
  | cons t xs ih =>
    simp only [coords,Interp.Xs,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,Spacing.shift] at ih ⊢
    omega

private theorem queen_x {gs : List Cell} {a : Int}
    (len : gs.length = 19) (mean : Interp.U gs = 19*(37+a)) :
    (coords (gs.map Prod.fst) a).sum = 0 := by
  have e : Interp.Xs (gs.map Prod.fst) = Interp.U gs :=
    by simp [Interp.Xs,Interp.U,Function.comp_def]
  rw [coords_sum,e,List.length_map,len,mean]
  omega

private theorem queen_y {gs : List Cell}
    (len : gs.length = 19) (mean : Interp.V gs = 19*(37+0)) :
    (coords (gs.map Prod.snd) 0).sum = 0 := by
  have e : Interp.Xs (gs.map Prod.snd) = Interp.V gs :=
    by simp [Interp.Xs,Interp.V,Function.comp_def]
  rw [coords_sum,e,List.length_map,len,mean]
  omega

private theorem labels {xs ys : List Nat} {gs : List Cell}
    (v : Axis xs ys (gs.map Prod.swap) 0) (a : Int) :
    ((diff gs a 0).map Neg.neg).Perm (plus gs a 0) ∧
    (diff gs a 0).Nodup ∧ (plus gs a 0).Nodup := by
  have eq : diff (gs.map Prod.swap) 0 a = (diff gs a 0).map Neg.neg ∧
      plus (gs.map Prod.swap) 0 a = plus gs a 0 := by
    simp only [diff,plus,Spacing.D,Spacing.S,List.map_map,Function.comp_def,Spacing.move,
      Prod.fst_swap,Prod.snd_swap]
    constructor <;> apply List.map_congr_left <;> intro x hx <;> omega
  have p := v.labels a
  have n := v.ndD a
  have m := v.ndS a
  rw [eq.1,eq.2] at p
  rw [eq.1,List.Nodup,List.pairwise_map] at n
  rw [eq.2] at m
  exact ⟨p,n.imp (by intro x y ne e; exact ne (congrArg Neg.neg e)),m⟩

private theorem cover_grid {qs : List Cell} {i j : Nat} {a : Int} {gs : List Cell}
    (dom : Dominates 75 qs) (e : groupAt qs i j = gs)
    (p : ((diff gs a 0).map Neg.neg).Perm (plus gs a 0)) :
    Cover (coords (rows qs j) 0) (coords (columns qs i) a) (plus gs a 0) (plus gs a 0) := by
  intro y hy x hx
  have g : GridCovered (columns qs i) (rows qs j) (groupAt qs i j) :=
    subgrid_colour (vacancy_grid dom) i j
  rw [e] at g
  have c : Cover (coords (columns qs i) a) (coords (rows qs j) 0)
      (diff gs a 0) (plus gs a 0) := translate_grid g _ _
  rcases c x hx y hy with hd|hs
  · exact .inl (p.subset (List.mem_map.mpr ⟨_,hd,by omega⟩))
  · exact .inr (by rwa [Int.add_comm])

private theorem mirror_bound {r t k : List Int} (nr : r.Nodup) (nt : t.Nodup)
    (lr : r.length=18) (lt : t.length=19) (lk : k.length=19) (sk : Symmetric k)
    (cov : Cover r t k k) : (mirror t).length ≤ 22 := by
  have c : Cover t r k k := by
    intro x hx y hy
    rcases cov y hy x hx with hd|hs
    · left
      rw [← Int.neg_sub]
      exact sk _ hd
    · exact .inr (by rwa [Int.add_comm])
  have lo := size_subset nt (show t ⊆ mirror t from fun _ h => mem_mirror.mpr (.inl h))
  have nm : (mirror t).Nodup := nd_distinct _
  have := Spacing.two_directions nm nr (by omega) (by omega) (mirror_cover c)
  omega

private theorem label_range {qs : List Cell} {i j : Nat} {a z : Int}
    (ok : Legal 75 qs) (hz : z ∈ plus (groupAt qs i j) a 0) :
    -74 ≤ z+a ∧ z+a ≤ 74 ∧ (z+a)%2 = ((i+j)%2 : Nat) := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  have hp : (q.1+q.2)%2=(i+j)%2 := beq_iff_eq.mp (List.mem_filter.mp hq).2
  obtain ⟨qx,qy⟩ := ok.2 q (List.mem_filter.mp hq).1
  simp only [Spacing.move,Spacing.shift] at e
  omega

private theorem make_board {qs : List Cell} {i j : Nat} {a : Int}
    (h : Full.Row39 qs) (ci : i ≤ 1) (rj : j ≤ 1)
    (x20 : vc qs i = 20) (x19 : vc qs (1-i) = 19)
    (y20 : vr qs j = 20) (y18 : vr qs (1-j) = 18)
    (al : -18 ≤ a) (ah : a ≤ 18)
    (w : Both (columns qs i) (rows qs j) (first qs i j) a 0)
    (v : Axis (rows qs j) (columns qs (1-i)) ((second qs i j).map Prod.swap) 0)
    (vm : Interp.V (second qs i j) = 19*(37+0)) : Board qs i j a := by
  have lf := w.cols.num
  have ls : (second qs i j).length = 19 := by simpa using v.num
  obtain ⟨pk,nx,nk⟩ := labels w.rows a
  obtain ⟨ph,mx,nh⟩ := labels v a
  have par : (37+a+i)%2 = 1-(j:Int) := by
    have n := w.cols.size
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega :
      0 < (coords (columns qs i) a).length))
    have px := shifted_range hz
    have py := shifted_range (w.axes.subset hz)
    omega
  refine ⟨h,ci,rj,x20,x19,y20,y18,⟨al,ah⟩,par,w.axes,lf,ls,pk,ph,nx,mx,
    queen_x lf w.cols.queenMean,queen_y lf w.rowMean,queen_y ls vm,?_⟩
  have nt : (T qs i a).Nodup := shifted_nd _ _ _
  have nr : (R qs j).Nodup := shifted_nd _ _ _
  have sr : Symmetric (R qs j) := row_sym h _
  have lt : (T qs i a).length = 19 := by rw [T,coords,List.length_map]; exact x19
  have lr : (R qs j).length = 18 := by rw [R,coords,List.length_map]; exact y18
  have lk : (K qs i j a).length = 19 := by simp only [K,plus,Spacing.S,List.length_map,lf]
  have lh : (H qs i j a).length = 19 := by simp only [H,plus,Spacing.S,List.length_map,ls]
  have ef : groupAt qs (1-i) (1-j) = first qs i j := by
    unfold first groupAt
    rw [show (1-i+(1-j))%2=(i+j)%2 by omega]
  have es : groupAt qs i (1-j) = second qs i j := by
    unfold second groupAt
    rw [show (i+(1-j))%2=(1-i+j)%2 by omega]
  have tr := cover_grid h.dom ef pk
  refine ⟨by omega,w.cols.size,lt,lr,lk,lh,w.cols.nd,nt,nr,nk,nh,w.cols.sym,sr,
    w.symS,w.cols.nz,symmetric_no_zero nr sr (by rw [lr]),w.zeroS,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,tr,?_,cover_grid h.dom es ph,
    mirror_bound nr nt lr lt lk w.symS tr,w.cols.sum,zero_sum nr sr,zero_sum nk w.symS⟩
  · intro z hz
    have := shifted_range (w.axes.subset hz)
    omega
  · intro t ht
    have := shifted_range ht
    omega
  · intro r hr
    have := shifted_range hr
    omega
  · intro k hk
    have := label_range h.ok hk
    omega
  · intro u hu
    have := label_range h.ok hu
    omega
  · intro z hz
    have := shifted_range (w.axes.subset hz)
    omega
  · intro t ht
    have := shifted_range ht
    omega
  · intro r hr
    have := shifted_range hr
    omega
  · intro k hk
    have := label_range h.ok hk
    have := label_range h.ok (w.symS k hk)
    omega
  · intro u hu
    have := label_range h.ok hu
    omega
  · intro y hy
    exact cover_grid h.dom (i:=i) (j:=j) rfl pk y (w.axes.subset hy)
  · intro y hy
    exact cover_grid h.dom (i:=1-i) (j:=j) rfl ph y (w.axes.subset hy)

/-- On the 39 by 38 board the reflected vacant rows have zero mean in
each parity class. The two reflection theorems then put both colours
in the same translated frame, without centring T at its own mean. -/
theorem setup {qs : List Cell} (h : Full.Row39 qs) : ∃ (i j : Nat) (a : Int), Board qs i j a := by
  obtain ⟨⟨i,ci,x20,x19⟩,⟨j,rj,y20,y18⟩⟩ := choose_lines h
  obtain ⟨a,b,w,al,ah,_⟩ := board_square h.dom h.bal x20 y20
  obtain ⟨u,v,vm,_⟩ := board_rows h.dom h.bal (Nat.le_of_eq x19.symm) y20
  have y := zero_sum (shifted_nd _ _ _) (row_sym h j)
  have ly : (rows qs j).length = 20 := y20
  change (coords (rows qs j) 0).sum = 0 at y
  rw [coords_sum,ly] at y
  have := w.rows.lineMean
  have := v.lineMean
  have eb : b = 0 := by omega
  have eu : u = 0 := by omega
  subst b u
  exact ⟨i,j,a,make_board h ci rj x20 x19 y20 y18 al ah w v vm⟩

end Queen75.Nineteen
