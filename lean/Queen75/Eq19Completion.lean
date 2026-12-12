import Queen75.Eq19Split
import Queen75.Fourth

/-!
# Completion of three nineteen-element axes

For either colour the same nine labels cover two of the four smaller
rectangles. Their reflection centres become origins. Completing by
negation identifies the two full axes up to one point. When both
minor pieces already have a centre, both added entries are zero and
are allowed to repeat an existing zero.
-/
namespace Queen75.Eq19
open Four Large ZI Spacing
open Imbalance (Symmetric)

variable {qs : List Cell} {i a b : Nat}

def tile (ts : List Nat) (i a : Nat) (p : Int) :=
  sub (axis (piece (linesOf ts i) a)) p

def whole (ts : List Nat) (i : Nat) (p : Int) := sub (axis (linesOf ts i)) p

theorem halves (ts : List Nat) (i a : Nat) (hi : a%2=i) (p : Int) :
    (whole ts i p).Perm (tile ts i a p ++ tile ts i (a+2) p) := by
  have h : (linesOf ts i).Perm (piece (linesOf ts i) a ++ piece (linesOf ts i) (a+2)) := by
    have eq : (linesOf ts i).filter (fun x => !(x%4 == a%4)) = piece (linesOf ts i) (a+2) := by
      apply List.filter_congr
      intro x hx
      have := lines_parity _ _ _ hx
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [← eq]
    exact (List.filter_append_perm _ _).symm
  simpa only [whole,tile,axis,sub,List.map_append] using
    (h.map (fun n : Nat => (n:Int))).map (fun x : Int => x-p)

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

private theorem patch {x l : List Int} (m : Missing x l)
    (s : Symmetric l) :
    ∃ d, (d :: x).Perm l ∧ (d = 0 ∨ -d ∈ x) := by
  obtain ⟨d,h⟩ := m
  refine ⟨d,h.symm,?_⟩
  have t := h.subset (s _ (h.symm.subset List.mem_cons_self))
  rw [List.mem_cons] at t
  exact t.imp_left (by omega)

structure Match (xs ys : List Int) (d e : Int) : Prop where
  equal : (d :: xs).Perm (e :: ys)
  signs : (d :: xs).Perm ((d :: xs).map Neg.neg)
  xHole : d = 0 ∨ -d ∈ xs
  yHole : e = 0 ∨ -e ∈ ys

private theorem merge {r u x y xs ys z w : List Int}
    (px : xs.Perm (r ++ x)) (py : ys.Perm (u ++ y))
    (pr : r.Perm (r.map Neg.neg)) (pz : z.Perm (z.map Neg.neg))
    (h : (r ++ z).Perm (u ++ w)) {d e : Int}
    (dx : (d::x).Perm z) (ey : (e::y).Perm w)
    (d' : d = 0 ∨ -d ∈ x) (e' : e = 0 ∨ -e ∈ y) :
    Match xs ys d e := by
  have tx : (d::xs).Perm (r ++ z) := (px.cons d).trans
    ((List.perm_middle).symm.trans (dx.append_left _))
  have ty : (e::ys).Perm (u ++ w) := (py.cons e).trans
    ((List.perm_middle).symm.trans (ey.append_left _))
  have sg : (r ++ z).Perm ((r ++ z).map Neg.neg) := by
    rw [List.map_append]
    exact pr.append pz
  exact ⟨tx.trans (h.trans ty.symm),tx.trans (sg.trans (tx.symm.map _)),
    d'.imp_right (fun m => px.symm.subset (List.mem_append.mpr (.inr m))),
    e'.imp_right (fun m => py.symm.subset (List.mem_append.mpr (.inr m)))⟩

private theorem nine {r u x y l xs ys : List Int}
    (px : xs.Perm (r ++ x)) (py : ys.Perm (u ++ y))
    (nr : r.Nodup) (nu : u.Nodup) (nx : x.Nodup) (ny : y.Nodup)
    (lr : r.length = 10) (lu : u.length = 10) (lx : x.length = 9)
    (ly : y.length = 9) (ll : l.length = 9) (nl : l.Nodup)
    (sr : Symmetric r) (su : Symmetric u) (sl : Symmetric l)
    (zl : 0 ∈ l) (sq : Cover r u l l) (mn : Cover x y l l) :
    ∃ d e, Match xs ys d e := by
  have h := (centred_square nr nu sq (by omega) (by omega) sr su sl).1
  rcases fill_minor nx ny lx ly ll sl zl mn with ⟨xx,yy,_⟩ | ⟨_,_,v,nv,sv,_,mx,my,_⟩
  · have e : (0::l).Perm ((0::l).map Neg.neg) := by simpa using (neg_perm nl sl).cons 0
    exact ⟨0,0,merge px py (neg_perm nr sr) e (h.append_right _) (xx.cons 0)
      (yy.cons 0) (.inl rfl) (.inl rfl)⟩
  · obtain ⟨d,dx,d'⟩ := patch mx sv
    obtain ⟨e,ey,e'⟩ := patch my sv
    exact ⟨d,e,merge px py (neg_perm nr sr) (neg_perm nv sv) (h.append_right _) dx ey d' e'⟩

private theorem ten {r u x y l xs ys : List Int}
    (px : xs.Perm (r ++ x)) (py : ys.Perm (u ++ y))
    (nr : r.Nodup) (nu : u.Nodup) (nx : x.Nodup) (ny : y.Nodup)
    (lr : r.length = 10) (lu : u.length = 10) (lx : x.length = 9)
    (ly : y.length = 9) (ll : l.length = 9)
    (sr : Symmetric r) (su : Symmetric u) (sl : Symmetric l)
    (c : Cover r y l l) (f : Cover x u l l) :
    ∃ d e, Match xs ys d e := by
  obtain ⟨my,_,_⟩ := fill_rectangle nr ny lr ly ll sr sl c
  obtain ⟨mx,_,_⟩ := fill_rectangle nu nx lu lx ll su sl (flip f sl)
  obtain ⟨d,dx,d'⟩ := patch mx su
  obtain ⟨e,ey,e'⟩ := patch my sr
  exact ⟨d,e,merge px py (neg_perm nr sr) (neg_perm nu su) List.perm_append_comm dx ey d' e'⟩


private theorem centre_parity {ts : List Nat} {j c : Nat} {p : Int}
    (n : (axis (piece (linesOf ts j) c)).length=10)
    (s : Symmetric (tile ts j c p)) (h : c%2=j) : p%2 = j := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
    (show 0 < (axis (piece (linesOf ts j) c)).length by omega)
  have h' : x-p ∈ tile ts j c p := List.mem_map_of_mem hx
  have := residue (mem_sub.mp (s _ h'))
  have := residue hx
  omega

def diff (qs : List Cell) (i : Nat) (p q : Int) :=
  Spacing.D ((tint qs i).map (move p q))
def plus (qs : List Cell) (i : Nat) (p q : Int) :=
  Spacing.S ((tint qs i).map (move p q))


private theorem pick_mod (zs : List Int) (c r : Int) (hc : c%4 = r%4)
    (h : ∀ z ∈ zs, z%2=c%2) :
    (sub zs c).sum%4 = (2*(zs.length:Int) - 2*((pick zs r).length:Int))%4 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have s := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change ((z-c) :: sub zs c).sum%4 =
      (2*((z::zs).length:Int) - 2*((pick (z::zs) r).length:Int))%4
    simp only [List.sum_cons,List.length_cons,pick,List.filter_cons,beq_iff_eq] at s ⊢
    split <;> (try simp only [List.length_cons]) <;> omega

def Good (qs : List Cell) (i : Nat) (p q : Int) :=
  (diff qs i p q).sum%4=0 ∧ (plus qs i p q).sum%4=0

private theorem good {r u : List Int} {p q : Int} (h : Board qs)
    (g : Axes r u (diffs (tint qs i) a b) (sums (tint qs i) a b) p q)
    (hp : p%2=i) (hq : q%2=1) : Good qs i p q := by
  have dc : (0+(q-p))%4 = ((b:Int)-a)%4 :=
    beq_iff_eq.mp (List.mem_filter.mp (mem_sub.mp g.centre)).2
  have sc : (0+(q+p))%4 = ((b:Int)+a)%4 :=
    beq_iff_eq.mp (List.mem_filter.mp (mem_sub.mp (g.agree.subset g.centre))).2
  rw [Int.zero_add] at dc sc
  have len : (tint qs i).length = 19 := h.size _ (by omega)
  have hc (z : Cell) (hz : z ∈ tint qs i) : (z.1+z.2)%2=(i+1)%2 :=
    beq_iff_eq.mp (List.mem_filter.mp hz).2
  constructor
  · let ds := (tint qs i).map (fun z => (z.2:Int)-z.1)
    have eq : diff qs i p q = sub ds (q-p) := by
      simp only [diff,Spacing.D,sub,ds,List.map_map]
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply,move,shift]
      omega
    have v := pick_mod ds _ _ dc (by
      intro m hm
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      have := hc z hz
      omega)
    have n : (pick ds ((b:Int)-a)).length=9 := g.dSize
    rw [eq,v,n,show ds.length=19 by simp [ds,len]]
    decide
  · let ss := (tint qs i).map (fun z => (z.2:Int)+z.1)
    have eq : plus qs i p q = sub ss (q+p) := by
      simp only [plus,Spacing.S,sub,ss,List.map_map]
      apply List.map_congr_left
      intro z _
      simp only [Function.comp_apply,move,shift]
      omega
    have v := pick_mod ss _ _ sc (by
      intro m hm
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      have := hc z hz
      omega)
    have n : (pick ss ((b:Int)+a)).length=9 := g.sSize
    rw [eq,v,n,show ss.length=19 by simp [ss,len]]
    decide

/-- Both colours yield this condition for their respective columns,
using exactly the same row centre and row list. -/
theorem Pair.matched (h : Board qs) (v : Pair qs i a b) :
    ∃ p q d e : Int, 10*p = (R qs i a).sum ∧ 10*q = (U qs 1 b).sum ∧
      p%2=i ∧ q%2=1 ∧ Good qs i p q ∧
      Match (whole (qs.map Prod.fst) i p) (whole (qs.map Prod.snd) 1 q) d e := by
  have cv : GridCovered (cols qs i) (rows qs 1) (tint qs i) := h.grid i 1
  have c := axis_cover (piece_cover cv a b)
  have c' := axis_cover (piece_cover cv (a+2) (b+2))
  have f := axis_cover (piece_cover cv a (b+2))
  have f' := axis_cover (piece_cover cv (a+2) b)
  obtain ⟨dd,ss,dd',ss'⟩ := opposite_labels (tint qs i) a b
  rw [dd,ss] at c'
  rw [dd',ss'] at f'
  have px (p : Int) : (whole (qs.map Prod.fst) i p).Perm
      (sub (R qs i a) p ++ sub (X qs i a) p) := halves _ i a v.hx.ax p
  have py (q : Int) : (whole (qs.map Prod.snd) 1 q).Perm
      (sub (U qs 1 b) q ++ sub (Y qs 1 b) q) := halves _ 1 b v.hy.ax q
  have nx : (X qs i a).Nodup := R_nd _ _ _
  have ny : (Y qs 1 b).Nodup := U_nd _ _ _
  rcases v.labels with ⟨dl,sl⟩ | ⟨dl,sl⟩
  · obtain ⟨p,q,g⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
      v.x v.y (.inr v.x) (v.y.trans v.x.symm) dl sl (axis_parity _ _) (axis_parity _ _) c c
    obtain ⟨d,e,m⟩ := nine (px p) (py q) (sub_nd g.xNodup p) (sub_nd g.yNodup q)
      (sub_nd nx p) (sub_nd ny q) (by simp [sub,v.x]) (by simp [sub,v.y])
      (by simp [sub,v.u]) (by simp [sub,v.v]) (by simp [sub,dl]) (sub_nd g.dNodup _)
      g.xSymm g.ySymm g.symmetric g.centre (shifted_cover g c) (shifted_cover g c')
    exact ⟨p,q,d,e,g.xMean,g.yMean,centre_parity v.x g.xSymm v.hx.ax,
      centre_parity v.y g.ySymm v.hy.ax,good h g (centre_parity v.x g.xSymm v.hx.ax)
        (centre_parity v.y g.ySymm v.hy.ax),m⟩
  · obtain ⟨p,q,g⟩ := derive (R_nd ..) (U_nd ..) (R_nd ..) (U_nd ..)
      v.x v.y (.inl v.u) (v.v.trans v.u.symm) dl sl (axis_parity _ _) (axis_parity _ _) f f'
    obtain ⟨d,e,m⟩ := ten (px p) (py q) (sub_nd g.xNodup p) (sub_nd g.yNodup q)
      (sub_nd nx p) (sub_nd ny q) (by simp [sub,v.x]) (by simp [sub,v.y])
      (by simp [sub,v.u]) (by simp [sub,v.v]) (by simp [sub,dl])
      g.xSymm g.ySymm g.symmetric (shifted_cover g f) (shifted_cover g f')
    exact ⟨p,q,d,e,g.xMean,g.yMean,centre_parity v.x g.xSymm v.hx.ax,
      centre_parity v.y g.ySymm v.hy.ax,good h g (centre_parity v.x g.xSymm v.hx.ax)
        (centre_parity v.y g.ySymm v.hy.ax),m⟩

variable {xs ys : List Int} {d e : Int}

private theorem neg_sum (l : List Int) : (l.map Neg.neg).sum = -l.sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem Match.sums (m : Match xs ys d e) : xs.sum = -d ∧ ys.sum = -e := by
  have a := Even.perm_sum m.signs
  have b := Even.perm_sum m.equal
  rw [neg_sum,List.sum_cons] at a
  rw [List.sum_cons,List.sum_cons] at b
  omega

/-- The common nineteen-element row axis uniquely fixes the missing
entry by its first moment. -/
structure Common (qs : List Cell) (p₀ p₁ q d₀ d₁ e : Int) : Prop where
  parity : p₀%2=0 ∧ p₁%2=1 ∧ q%2=1
  modFour : Good qs 0 p₀ q ∧ Good qs 1 p₁ q
  first : Match (whole (qs.map Prod.fst) 0 p₀) (whole (qs.map Prod.snd) 1 q) d₀ e
  second : Match (whole (qs.map Prod.fst) 1 p₁) (whole (qs.map Prod.snd) 1 q) d₁ e

theorem Board.common (h : Board qs) : ∃ p₀ p₁ q d₀ d₁ e, Common qs p₀ p₁ q d₀ d₁ e := by
  obtain ⟨a₀,x₀⟩ := major (qs.map Prod.fst) 0 (by decide)
  obtain ⟨a₁,x₁⟩ := major (qs.map Prod.fst) 1 (by decide)
  obtain ⟨b,y⟩ := major (qs.map Prod.snd) 1 (by decide)
  obtain ⟨p₀,q,d₀,e,_,hq,h₀,hy,m₀,g₀⟩ := Pair.matched h (h.pair x₀ y)
  obtain ⟨p₁,q',d₁,e',_,hq',h₁,_,m₁,g₁⟩ := Pair.matched h (h.pair x₁ y)
  have eq : q'=q := by omega
  subst q'
  have := g₀.sums.2
  have := g₁.sums.2
  have eq : e'=e := by omega
  subst e'
  exact ⟨p₀,p₁,q,d₀,d₁,e,⟨h₀,h₁,hy⟩,⟨m₀,m₁⟩,g₀,g₁⟩

end Queen75.Eq19
