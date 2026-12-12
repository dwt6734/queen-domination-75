import Queen75.Moments
import Queen75.WideEnergy

/-!
# The full 40 by 38 grid, Part I.9

Coordinates have origin at the centre of the board. The lists of
diagonals use the convention y-x and y+x of ZI.Cover. Write h = 2λ
and v = 38μ, where λ and μ are the vacancy means. Multiplying each
centred coordinate by 38 suffices to make all calculations integral.
No classification of reflected grids is used here.
-/
namespace Queen75.Full
open Queen75.Even Queen75.Interp

def axis (ts : List Nat) := ts.map fun (i : Nat) => (i:Int)-37
def cols (qs : List Cell) := axis (vacant 75 (qs.map Prod.fst))
def rows (qs : List Cell) := axis (vacant 75 (qs.map Prod.snd))
def qX (qs : List Cell) := axis (qs.map Prod.fst)
def qY (qs : List Cell) := axis (qs.map Prod.snd)
def diff (qs : List Cell) := qs.map fun q => (q.2:Int) - (q.1:Int)
def plus (qs : List Cell) := qs.map fun q => (q.2:Int) + (q.1:Int) - 74
def cross (qs : List Cell) := (qs.map fun q => ((q.1:Int)-37)*((q.2:Int)-37)).sum

/-- Multiply coordinates by 38, then subtract 38 times their mean. -/
def centred (xs : List Int) (a : Int) := xs.map fun x => 38*x-a

/-- Sum of the three squared moments multiplied by 38 squared.
The third input is the unshifted list of difference labels. -/
def total (xs ys ds : List Int) (h v : Int) :=
  sq (centred xs (19*h)) + sq (centred ys v) + sq (centred ds (v-19*h))

theorem on_grid {qs : List Cell} (dom : Dominates 75 qs) :
    ZI.Cover (cols qs) (rows qs) (diff qs) (plus qs) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  obtain ⟨q,hq,hd|hs⟩ := vacancy_grid dom i hi j hj
  · exact .inl (List.mem_map.mpr ⟨q,hq,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨q,hq,by omega⟩)

theorem axis_nd {xs : List Nat} (h : xs.Nodup) : (axis xs).Nodup := by
  unfold axis List.Nodup
  rw [List.pairwise_map]; exact h.imp (by intro x y ne e; apply ne; omega)

theorem cols_nd (qs : List Cell) : (cols qs).Nodup :=
  axis_nd (List.nodup_range.sublist List.filter_sublist)

theorem rows_nd (qs : List Cell) : (rows qs).Nodup :=
  axis_nd (List.nodup_range.sublist List.filter_sublist)

private theorem sums (l m : List Int) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

private theorem squares (l m : List Int) : sq (l ++ m) = sq l + sq m := by
  unfold sq
  rw [List.map_append,sums]

private theorem axis_sum (xs : List Nat) :
    (axis xs).sum = Xs xs - 37*(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [axis,Xs,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem qX_sum (qs : List Cell) :
    (qX qs).sum = U qs - 37*(qs.length:Int) := by
  rw [qX,axis_sum,List.length_map]; simp only [Xs,U,List.map_map,Function.comp_def]

theorem qY_sum (qs : List Cell) :
    (qY qs).sum = V qs - 37*(qs.length:Int) := by
  rw [qY,axis_sum,List.length_map]; simp only [Xs,V,List.map_map,Function.comp_def]

/-- Decomposition by occupied lines, with repeated occurrences recorded
as a submultiset of the queen coordinates. -/
theorem accounting {ts : List Nat} (hb : ∀ i ∈ ts, i < 75) :
    ∃ R : List Int, R ⊆ axis ts ∧ (∀ x ∈ R, -37 ≤ x ∧ x ≤ 37) ∧
      R.length + 75 = ts.length + (vacant 75 ts).length ∧
      (axis ts).sum + (axis (vacant 75 ts)).sum = R.sum ∧
      sq (axis ts) + sq (axis (vacant 75 ts)) = 35150 + sq R := by
  let os := (List.range 75).filter ts.contains
  have hn : (axis os).Nodup := axis_nd (List.nodup_range.sublist List.filter_sublist)
  have hs : axis os ⊆ axis ts := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  obtain ⟨r,hr⟩ := extraction _ _ hn hs
  have hp : (axis os ++ axis (vacant 75 ts)).Perm (axis (List.range 75)) := by
    unfold axis
    rw [← List.map_append]
    exact (List.filter_append_perm ts.contains (List.range 75)).map _
  have hsub : r ⊆ axis ts := fun _ hx => hr.symm.subset (List.mem_append.mpr (.inr hx))
  refine ⟨r,hsub,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hsub hx)
    have := hb i hi
    omega
  · have h1 := hp.length_eq
    have h2 := hr.length_eq
    simp only [axis,List.length_append,List.length_map,List.length_range] at h1 h2
    omega
  · have h1 := perm_sum hp
    rw [sums,show (axis (List.range 75)).sum = 0 by decide +kernel] at h1
    rw [perm_sum hr,sums]
    omega
  · have h1 : sq (axis os ++ axis (vacant 75 ts)) = sq (axis (List.range 75)) :=
      perm_sum (hp.map _)
    have h2 : sq (axis ts) = sq (axis os ++ r) := perm_sum (hr.map _)
    rw [squares,show sq (axis (List.range 75)) = 35150 by decide +kernel] at h1
    rw [h2,squares]
    omega


private theorem cross_shift (qs : List Cell) :
    cross qs = W qs - 37*U qs - 37*V qs + 1369*(qs.length:Int) := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    simp only [cross,W,U,V,List.map_cons,List.sum_cons,List.length_cons,
      Int.sub_mul,Int.mul_sub,Int.mul_comm _ 37] at ih ⊢
    omega

/-- Integrality of twice the column mean follows already from
38 X = 40 U. The mixed moment also has a denominator-free form. -/
private theorem first_moments {qs : List Cell} (hd : Dominates 75 qs)
    (hl : qs.length = 38) (hx : (vacant 75 (qs.map Prod.fst)).length = 40)
    (hy : (vacant 75 (qs.map Prod.snd)).length = 38) :
    ∃ h v : Int, (cols qs).sum = 20*h ∧ (qX qs).sum = 19*h ∧
      (rows qs).sum = v ∧ (qY qs).sum = v ∧ 2*cross qs = h*v := by
  have nx : (vacant 75 (qs.map Prod.fst)).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have ny : (vacant 75 (qs.map Prod.snd)).Nodup :=
    List.nodup_range.sublist List.filter_sublist
  have cv := vacancy_grid hd
  have ex := mean_even nx ny cv (by omega) (by omega) (by omega) (by omega)
  have ey := mean_even ny nx (swap_grid cv) (by omega) (by omega)
    (by rw [List.length_map]; omega) (by omega)
  have ew := covariance nx ny cv (by omega) (by omega) (by omega)
  rw [List.length_map,
    show U (qs.map Prod.swap) = V qs by simp [U,V,Function.comp_def]] at ey
  rw [hl,hx] at ex
  rw [hl,hy] at ey
  rw [hl] at ew
  let h := (cols qs).sum - (qX qs).sum
  have hh : (cols qs).sum = 20*h ∧ (qX qs).sum = 19*h := by
    unfold h cols
    rw [axis_sum,qX_sum,hx,hl]
    omega
  have hv : (rows qs).sum = (qY qs).sum := by
    rw [rows,axis_sum,qY_sum,hy,hl]
    omega
  refine ⟨h,(qY qs).sum,hh.1,hh.2,hv,rfl,?_⟩
  have u : U qs = 19*h+1406 := by
    have he := hh.2; rw [qX_sum,hl] at he; omega
  rw [cross_shift,qY_sum,hl,u]
  rw [u] at ew
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
    Int.mul_comm h 1406,Int.mul_comm h 37] at ew ⊢
  omega

theorem labels (qs : List Cell) :
    (diff qs).sum = (qY qs).sum - (qX qs).sum ∧
    (plus qs).sum = (qY qs).sum + (qX qs).sum ∧
    sq (diff qs) = sq (qX qs) + sq (qY qs) - 2*cross qs ∧
    sq (plus qs) = sq (qX qs) + sq (qY qs) + 2*cross qs := by
  induction qs with
  | nil => decide
  | cons p qs ih =>
    have d : (p.2:Int)-(p.1:Int) = ((p.2:Int)-37)-((p.1:Int)-37) := by omega
    have s : (p.2:Int)+(p.1:Int)-74 = ((p.2:Int)-37)+((p.1:Int)-37) := by omega
    simp only [diff,plus,qX,qY,axis,cross,sq,List.map_cons,List.sum_cons] at ih ⊢
    rw [d,s]
    generalize (p.1:Int)-37 = a
    generalize (p.2:Int)-37 = b
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm b a] at ih ⊢
    omega

theorem sq_centred (l : List Int) (a : Int) :
    sq (centred l a) = 1444*sq l - 76*(a*l.sum) + (l.length:Int)*(a*a) := by
  induction l with
  | nil => simp [sq,centred]
  | cons x l ih =>
    change (38*x-a)*(38*x-a) + sq (centred l a) =
      1444*(x*x+sq l)-76*(a*(x+l.sum))+(((x::l).length):Int)*(a*a)
    rw [ih,List.length_cons,Int.ofNat_succ]
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.one_mul,
      Int.mul_assoc,Int.mul_left_comm x 38,Int.mul_comm x a,Int.mul_left_comm a 38]
    omega

/-- If h and v are twice the column mean and 38 times the row mean,
then centring a difference or sum label removes the covariance term. -/
private theorem combine {qs : List Cell} {h v : Int} (hl : qs.length=38)
    (hu : (qX qs).sum = 19*h) (hv : (qY qs).sum = v)
    (hw : 2*cross qs = h*v) :
    sq (centred (diff qs) (v-19*h)) =
      sq (centred (qX qs) (19*h)) + sq (centred (qY qs) v) ∧
    sq (centred (plus qs) (v+19*h)) =
      sq (centred (qX qs) (19*h)) + sq (centred (qY qs) v) := by
  obtain ⟨d,s,d2,s2⟩ := labels qs
  have lx : (qX qs).length = 38 := by simp [qX,axis,hl]
  have ly : (qY qs).length = 38 := by simp [qY,axis,hl]
  have ld : (diff qs).length = 38 := by simp [diff,hl]
  have ls : (plus qs).length = 38 := by simp [plus,hl]
  simp only [sq_centred,d,s,hu,hv,d2,s2,hw,lx,ly,ld,ls,Int.sub_mul,
    Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm v 19,
    Int.mul_comm v h]
  omega


private theorem nn (x : Int) : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega

private theorem three {r : List Int} {h : Int} (hl : r.length = 3)
    (hb : ∀ x ∈ r, -37 ≤ x ∧ x ≤ 37) (hs : r.sum = 39*h) :
    -2 ≤ h ∧ h ≤ 2 ∧ 507*(h*h) ≤ sq r := by
  match r with
  | [] | [_] | [_,_] => simp at hl
  | a::b::c::d::l => simp only [List.length_cons] at hl; omega
  | [a,b,c] =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    have h1 := nn (a-b)
    have h2 := nn (a-c)
    have h3 := nn (b-c)
    have ht := congrArg (fun x => x*x) hs
    simp only [sq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero] at hs ht ⊢
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm b a,
      Int.mul_comm c a,Int.mul_comm c b,Int.mul_assoc,Int.mul_left_comm h 39] at ht h1 h2 h3
    omega

private theorem second {qs : List Cell} {h v : Int} {r : List Int}
    (hl : qs.length = 38) (lx : (cols qs).length=40) (ly : (rows qs).length=38)
    (sx : (cols qs).sum = 20*h) (sy : (rows qs).sum = v)
    (hu : (qX qs).sum = 19*h) (hv : (qY qs).sum = v)
    (hw : 2*cross qs = h*v)
    (ex : sq (qX qs) + sq (cols qs) = 35150 + sq r)
    (ey : sq (qY qs) + sq (rows qs) = 35150 + (2*v)*(2*v)) :
    total (cols qs) (rows qs) (diff qs) h v =
      1444*(70300 + sq r + (2*v)*(2*v)) - 78*((19*h)*(19*h)) - 76*(v*v) := by
  have lu : (qX qs).length = 38 := by simp [qX,axis,hl]
  have lv : (qY qs).length = 38 := by simp [qY,axis,hl]
  rw [total,(combine hl hu hv hw).1]
  simp only [sq_centred,sx,sy,hu,hv,lx,ly,lu,lv,Int.mul_assoc,
    Int.mul_left_comm h 19,Int.mul_left_comm h 20] at ey ⊢
  omega

/-- Moment and occurrence data for a 40 by 38 vacancy grid. -/
structure Data (qs : List Cell) (r : List Int) (h v : Int) : Prop where
  length : qs.length = 38
  nx : (cols qs).length = 40
  ny : (rows qs).length = 38
  cover : ZI.Cover (cols qs) (rows qs) (diff qs) (plus qs)
  sx : (cols qs).sum = 20*h
  sy : (rows qs).sum = v
  su : (qX qs).sum = 19*h
  sv : (qY qs).sum = v
  mixed : 2*cross qs = h*v
  sd : (diff qs).sum = v-19*h
  ss : (plus qs).sum = v+19*h
  nr : r.length = 3
  rsub : r ⊆ qX qs
  sr : r.sum = 39*h
  rho : 2*v ∈ qY qs
  bh : -2 ≤ h ∧ h ≤ 2
  bv : -18 ≤ v ∧ v ≤ 18
  ex : sq (qX qs) + sq (cols qs) = 35150 + sq r
  ey : sq (qY qs) + sq (rows qs) = 35150 + (2*v)*(2*v)
  cauchy : 507*(h*h) ≤ sq r
  labelD : sq (centred (diff qs) (v-19*h)) =
    sq (centred (qX qs) (19*h)) + sq (centred (qY qs) v)
  labelS : sq (centred (plus qs) (v+19*h)) =
    sq (centred (qX qs) (19*h)) + sq (centred (qY qs) v)
  energy : total (cols qs) (rows qs) (diff qs) h v =
    1444*(70300 + sq r + (2*v)*(2*v)) - 78*((19*h)*(19*h)) - 76*(v*v)
  lower : 1444*70300 ≤ total (cols qs) (rows qs) (diff qs) h v


/-- Equation (E) with denominator 38 squared cleared. -/
theorem full_moments {qs : List Cell} (hb : Legal 75 qs) (hd : Dominates 75 qs)
    (hl : qs.length = 38) (hx : (vacant 75 (qs.map Prod.fst)).length = 40)
    (hy : (vacant 75 (qs.map Prod.snd)).length = 38) :
    ∃ r h v, Data qs r h v := by
  obtain ⟨h,v,sx,hu,sy,hv,hw⟩ := first_moments hd hl hx hy
  obtain ⟨r,sub,bx,nr,sr,ex⟩ := accounting (ts := qs.map Prod.fst) (by
    intro i hi; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi; exact (hb.2 q hq).1)
  obtain ⟨s,sub',by',ns,ss,ey⟩ := accounting (ts := qs.map Prod.snd) (by
    intro i hi; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi; exact (hb.2 q hq).2)
  rw [List.length_map] at nr ns
  have nr3 : r.length = 3 := by omega
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show s.length = 1 by omega)
  change (qX qs).sum + (cols qs).sum = r.sum at sr
  change (qY qs).sum + (rows qs).sum = [a].sum at ss
  simp only [List.sum_cons,List.sum_nil,Int.add_zero] at ss
  have ea : a = 2*v := by omega
  clear ss; subst a
  change sq (qY qs) + sq (rows qs) = 35150 + sq [2*v] at ey
  rw [show sq [2*v] = (2*v)*(2*v) by simp [sq]] at ey
  have sr' : r.sum = 39*h := by omega
  obtain ⟨bh,bh',hc⟩ := three nr3 bx sr'
  have bv := by' _ List.mem_cons_self
  have nx : (cols qs).length = 40 := by simp [cols,axis,hx]
  have ny : (rows qs).length = 38 := by simp [rows,axis,hy]
  obtain ⟨sd,ss',_⟩ := labels qs
  obtain ⟨ld,ls⟩ := combine hl hu hv hw
  have en := second hl nx ny sx sy hu hv hw ex ey
  refine ⟨r,h,v,hl,nx,ny,on_grid hd,sx,sy,hu,hv,hw,by omega,by omega,nr3,
    sub,sr',sub' List.mem_cons_self,⟨bh,bh'⟩,by omega,ex,ey,hc,ld,ls,en,?_⟩
  have ph := nn h
  have pv := nn v
  simp only [Int.mul_assoc,Int.mul_left_comm h 19,Int.mul_left_comm v 2,
    Int.mul_add,Int.mul_sub] at en
  omega


theorem centred_nd {xs : List Int} (nx : xs.Nodup) (a : Int) :
    (centred xs a).Nodup := by
  unfold centred List.Nodup
  rw [List.pairwise_map]; exact nx.imp (by intro x y ne e; apply ne; omega)

theorem centred_sum (xs : List Int) (a : Int) :
    (centred xs a).sum = 38*xs.sum - (xs.length:Int)*a := by
  induction xs with
  | nil => simp [centred]
  | cons x xs ih =>
    simp only [centred,List.map_cons,List.sum_cons,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul] at ih ⊢
    omega

variable {qs : List Cell} {r : List Int} {h v : Int}

theorem Data.centred_cover (d : Data qs r h v) :
    ZI.Cover (centred (cols qs) (19*h)) (centred (rows qs) v)
      (centred (diff qs) (v-19*h)) (centred (plus qs) (v+19*h)) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  rcases d.cover i hi j hj with hd|hs
  · exact .inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,hs,by omega⟩)

/-- Equation (F) follows by applying the wide-grid identity after rescaling. -/
theorem Data.equation_F (d : Data qs r h v) :
    37*(19*sq (centred (cols qs) (19*h)) - 20*sq (centred (rows qs) v)) =
      20*sq (centred (diff qs) (v-19*h)) := by
  have dl : (diff qs).length = 38 := by simp [diff,d.length]
  have sl : (plus qs).length = 38 := by simp [plus,d.length]
  have hh := ZI.wide_energy (centred_nd (cols_nd qs) _) (centred_nd (rows_nd qs) _)
    d.centred_cover (by simp [centred,d.nx]) (by simp [centred,d.ny])
    (by simp [centred,dl]) (by simp [centred,sl])
    (by rw [centred_sum,d.sx,d.nx]; omega) (by rw [centred_sum,d.sy,d.ny]; omega)
    (by rw [centred_sum,d.sd,dl]; omega) (by rw [centred_sum,d.ss,sl]; omega)
  rw [d.labelS,← d.labelD] at hh
  omega


private theorem splitV (qs : List Cell) :
    V qs = V (byParity squareSum qs 0) + V (byParity squareSum qs 1) ∧
    (U qs + V qs)%2 = ((byParity squareSum qs 1).length:Int)%2 := by
  induction qs with
  | nil => decide
  | cons p qs ih =>
    rcases (show (p.1+p.2)%2 = 0 ∨ (p.1+p.2)%2 = 1 by omega) with a|a <;>
      simp [U,V,squareSum,byParity,List.filter_cons,a] at ih ⊢ <;> omega

private theorem axis_parity (ts : List Nat) :
    (axis ts).sum%2 = ((byParity id ts 0).length:Int)%2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases hh : t%2 = 0 <;>
      simp [axis,byParity,List.filter_cons,hh] at ih ⊢ <;> omega

private theorem class_mean (dom : Dominates 75 qs) (i j k : Nat)
    (he : (i+j)%2=k) (hc : vc qs i = 20) (hr : vr qs j = 20)
    (hl : (byParity squareSum qs k).length = 19) :
    19*Xs (byParity id (vacant 75 (qs.map Prod.snd)) j) =
      20*V (byParity squareSum qs k) := by
  have g := subgrid_colour (vacancy_grid dom) i j
  rw [he] at g
  unfold vc at hc
  unfold vr at hr
  have m := mean_even (xs := byParity id (vacant 75 (qs.map Prod.snd)) j)
    (ys := byParity id (vacant 75 (qs.map Prod.fst)) i) ((List.nodup_range.sublist List.filter_sublist).sublist
    List.filter_sublist) ((List.nodup_range.sublist List.filter_sublist).sublist
    List.filter_sublist) (swap_grid g) (by omega) (by omega)
    (by rw [List.length_map]; omega) (by omega)
  rw [List.length_map,hl,hr] at m
  simpa [U,V,Function.comp_def] using m

private theorem tiny {a b t y : Int} (m : 19*t = 20*a) (n : 19*t = 20*b)
    (s : y = a+b) (q : y - 37*38 = v) (hv : -18 ≤ v ∧ v ≤ 18) : v = 0 := by
  have eq : v = 38*(t-a-37) := by omega
  by_cases h : t-a-37 = 0
  · rw [h] at eq; omega
  · omega

/-- For a balanced board the split of the rows tells which of h and v
is odd. In the 20+18 case the row mean vanishes altogether. -/
theorem Data.parity (d : Data qs r h v) (dom : Dominates 75 qs) (b : Balanced19 qs) :
    vc qs 0 = 20 ∧ vc qs 1 = 20 ∧
    ((vr qs 0 = 19 ∧ vr qs 1 = 19 ∧ h%2 = 0 ∧ v%2 = 1) ∨
     ((vr qs 0 = 20 ∨ vr qs 1 = 20) ∧ (h=1 ∨ h= -1) ∧ v=0)) := by
  have tx : vc qs 0 + vc qs 1 = 40 := by
    have := d.nx; rw [cols,axis,List.length_map] at this
    exact (parity_lengths id (vacant 75 (qs.map Prod.fst))).trans this
  have ty : vr qs 0 + vr qs 1 = 38 := by
    have := d.ny; rw [rows,axis,List.length_map] at this
    exact (parity_lengths id (vacant 75 (qs.map Prod.snd))).trans this
  obtain ⟨a,c,_,x,_,y,_,u,_,w,_⟩ := b
  have x0 : vc qs 0 = 20 := by omega
  have x1 : vc qs 1 = 20 := by omega
  refine ⟨x0,x1,?_⟩
  have pv : v%2 = (vr qs 0:Int)%2 := by rw [← d.sy]; exact axis_parity (vacant 75 (qs.map Prod.snd))
  obtain ⟨split,ph⟩ := splitV qs
  have su := d.su
  have sv := d.sv
  rw [qX_sum,d.length] at su
  rw [qY_sum,d.length] at sv
  have bh := d.bh
  have bv := d.bv
  rw [c] at ph
  have hp : (h+v)%2 = 1 := by omega
  clear ph su
  by_cases h0 : vr qs 0 = 20
  · have m := class_mean dom 0 0 0 rfl x0 h0 a
    have n := class_mean dom 1 0 1 rfl x1 h0 c
    have eq := tiny m n split sv bv
    exact .inr ⟨.inl h0,by clear m n; omega,eq⟩
  by_cases h1 : vr qs 1 = 20
  · have m := class_mean dom 0 1 1 rfl x0 h1 c
    have n := class_mean dom 1 1 0 rfl x1 h1 a
    have eq := tiny n m split sv bv
    exact .inr ⟨.inr h1,by clear m n; omega,eq⟩
  left
  omega

end Queen75.Full
