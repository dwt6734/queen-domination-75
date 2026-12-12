import Std
import Queen75.Frame
import Queen75.Residues

/-!
Part IV.8. Spacing three is impossible in either final vacancy profile.
Here the queen lists and all four vacancy axes are data in translated
integer coordinates. We assume diagonal coverage on each of the four
products of parity classes and at least 17 labels divisible by three
in each direction of the first colour.
-/
namespace Queen75
namespace Spacing

abbrev Pt := Int × Int

def Covered (xs ys ds ss : List Int) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, y - x ∈ ds ∨ y + x ∈ ss

def D (qs : List Pt) := qs.map (fun q => q.2 - q.1)
def S (qs : List Pt) := qs.map (fun q => q.2 + q.1)
def rows (qs : List Pt) := qs.map Prod.snd
def res (i : Int) (xs : List Int) := xs.filter (fun x => x % 3 == i)
def nr (i : Int) (xs : List Int) := (res i xs).length

/- The signed-coordinate perimeter argument follows Frame.lean. We
separate the two directions because their lists need not be equipotent. -/
private theorem extremes {xs : List Int} (hn : xs.Nodup) (hs : 2 ≤ xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a < b ∧ ∀ x ∈ xs, a ≤ x ∧ x ≤ b := by
  letI : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨by intros; omega⟩
  have ne : xs ≠ [] := by rintro rfl; simp at hs
  cases h : xs.min? with
  | none => exact (ne (List.min?_eq_none_iff.mp h)).elim
  | some a =>
    obtain ⟨ha,lo⟩ := (List.min?_eq_some_iff (fun x : Int => Int.le_refl x)
      (by intros; omega) (fun _ _ _ => Int.le_min) (by intros; omega)).mp h
    cases g : xs.max? with
    | none => exact (ne (List.max?_eq_none_iff.mp g)).elim
    | some b =>
      obtain ⟨hb,hi⟩ := (List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
        (by intros; omega) (fun _ _ _ => Int.max_le)).mp g
      refine ⟨a,ha,b,hb,?_,fun x hx => ⟨lo x hx,hi x hx⟩⟩
      by_cases lt : a < b
      · exact lt
      · have sub : xs ⊆ [a] := by
          intro x hx
          have := lo x hx
          have := hi x hx
          simp only [List.mem_singleton]
          omega
        have := size_subset hn sub
        simp at this
        omega

private def perimeter (xs ys : List Int) (a b c d : Int) :=
  ((xs.map fun x => (x,c)) ++ (xs.map fun x => (x,d))) ++
  ((ys.map fun y => (a,y)) ++ (ys.map fun y => (b,y)))

private theorem perimeter_nodup {xs ys : List Int} {a b c d : Int}
    (hx : xs.Nodup) (hy : ys.Nodup) (hab : a < b) (hcd : c < d)
    (hc : c ∉ ys) (hd : d ∉ ys) : (perimeter xs ys a b c d).Nodup := by
  unfold perimeter List.Nodup
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · rw [List.pairwise_map]; exact hx.imp (by simp)
  · rw [List.pairwise_map]; exact hx.imp (by simp)
  · simp [Int.ne_of_lt hcd]
  · rw [List.pairwise_map]; exact hy.imp (by simp)
  · rw [List.pairwise_map]; exact hy.imp (by simp)
  · simp [Int.ne_of_lt hab]
  · intro p hp q hq he
    have hh : p.2 = c ∨ p.2 = d := by
      rcases List.mem_append.mp hp with h|h <;>
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp h <;> simp
    have hk : q.2 ∈ ys := by
      rcases List.mem_append.mp hq with h|h <;>
        obtain ⟨y,hm,rfl⟩ := List.mem_map.mp h <;> exact hm
    rw [← he] at hk
    rcases hh with h|h
    · exact hc (h ▸ hk)
    · exact hd (h ▸ hk)


private def de (a b c d r : Int) : List Pt :=
  [(max a (c-r), max c (a+r)), (min b (d-r), min d (b+r))]

private def se (a b c d r : Int) : List Pt :=
  [(max a (r-d), min d (r-a)), (min b (r-c), max c (r-b))]

private theorem twice (f : Int → List Pt) (h : ∀ z, (f z).length = 2) (xs : List Int) :
    (xs.flatMap f).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]
    omega

theorem two_directions {xs ys ds ss : List Int} (cx : xs.Nodup) (ry : ys.Nodup)
    (lx : 2 ≤ xs.length) (ly : 2 ≤ ys.length) (cov : Covered xs ys ds ss) :
    xs.length + ys.length ≤ ds.length + ss.length + 2 := by
  obtain ⟨a,ha,b,hb,ab,ex⟩ := extremes cx lx
  obtain ⟨c,hc,d,hd,cd,ey⟩ := extremes ry ly
  let middle := (ys.erase c).erase d
  have hd' : d ∈ ys.erase c := (List.mem_erase_of_ne (Ne.symm (Int.ne_of_lt cd))).mpr hd
  have lm : middle.length = ys.length - 2 := by
    unfold middle
    rw [List.length_erase_of_mem hd', List.length_erase_of_mem hc]
    omega
  have dm : middle.Nodup := (ry.erase c).erase d
  have hm : middle ⊆ ys :=
    fun _ h => List.erase_subset (List.erase_subset h)
  have m1 : c ∉ middle := fun h => ry.not_mem_erase (List.erase_subset h)
  have m2 : d ∉ middle := (ry.erase c).not_mem_erase
  have nd := perimeter_nodup cx dm ab cd m1 m2

  let pool := ds.flatMap (de a b c d) ++ ss.flatMap (se a b c d)
  have cover_edge : ∀ x ∈ xs, ∀ y ∈ ys,
      (x = a ∨ x = b ∨ y = c ∨ y = d) → (x,y) ∈ pool := by
    intro x hx y hy edge
    obtain ⟨xl,xh⟩ := ex x hx
    obtain ⟨yl,yh⟩ := ey y hy
    apply List.mem_append.mpr
    rcases cov x hx y hy with h | h
    · left
      refine List.mem_flatMap.mpr ⟨y-x,h,?_⟩
      simp only [de,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      rcases edge with e | e | e | e
      · left; omega
      · right; omega
      · left; omega
      · right; omega
    · right
      refine List.mem_flatMap.mpr ⟨y+x,h,?_⟩
      simp only [se,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      rcases edge with e | e | e | e
      · left; omega
      · right; omega
      · right; omega
      · left; omega
  have sub : perimeter xs middle a b c d ⊆ pool := by
    intro p hp
    simp only [perimeter, List.mem_append,List.mem_map] at hp
    rcases hp with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩))
    · exact cover_edge x hx c hc (by simp)
    · exact cover_edge x hx d hd (by simp)
    · exact cover_edge a ha y (hm hy) (by simp)
    · exact cover_edge b hb y (hm hy) (by simp)
  have h := size_subset nd sub

  simp only [perimeter, pool, List.length_append, List.length_map, lm,
    twice (de a b c d) (fun _ => rfl), twice (se a b c d) (fun _ => rfl)] at h
  omega

private theorem count3 (xs : List Int) :
    nr 0 xs + nr 1 xs + nr 2 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold nr res at *
    have tri : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases tri with h | h | h <;> simp [List.filter_cons,h] <;> omega

private theorem nzLength {xs : List Int} (hx : ∀ x ∈ xs, x % 3 ≠ 0) :
    nr 1 xs + nr 2 xs = xs.length := by
  have h0 : res 0 xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a h
    obtain ⟨ha,hb⟩ := List.mem_filter.mp h
    exact hx a ha (beq_iff_eq.mp hb)
  have hz : nr 0 xs = 0 := by simp [nr,h0]
  have := count3 xs
  omega

private theorem axisBound (xs : List Int) (i : Int) (ax : ParityAxis xs) :
    nr i xs ≤ 13 := by
  obtain ⟨c,hc⟩ := ax.bounds
  let f : Int → Nat := fun x => ((x-c)/6).toNat
  have nd : ((res i xs).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hh : (res i xs).Nodup := ax.distinct.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ hh
    intro x y hx hy hxy
    obtain ⟨hx,mx⟩ := List.mem_filter.mp hx
    obtain ⟨hy,my⟩ := List.mem_filter.mp hy
    have ex := hc x hx
    have ey := hc y hy
    have px : x % 3 = i := beq_iff_eq.mp mx
    have py : y % 3 = i := beq_iff_eq.mp my
    have p := ax.parity x hx y hy
    unfold f
    omega
  have sub : (res i xs).map f ⊆ List.range 13 := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    have := hc x (List.mem_filter.mp hx).1
    apply List.mem_range.mpr
    unfold f
    omega
  have lim := size_subset nd sub
  rw [List.length_map,List.length_range] at lim
  exact lim

private theorem rowBound (ys : List Int) (nd : ys.Nodup)
    (hs : ∃ c : Int, ∀ y ∈ ys, c ≤ y ∧ y ≤ c + 74) :
    nr 0 ys ≤ 25 := by
  obtain ⟨c,hc⟩ := hs
  let f : Int → Nat := fun y => ((y-c)/3).toNat
  have nod : ((res 0 ys).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hh : (res 0 ys).Nodup := nd.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ hh
    intro x y hx hy hxy
    obtain ⟨hx,mx⟩ := List.mem_filter.mp hx
    obtain ⟨hy,my⟩ := List.mem_filter.mp hy
    have ex := hc x hx
    have ey := hc y hy
    have px : x % 3 = 0 := beq_iff_eq.mp mx
    have py : y % 3 = 0 := beq_iff_eq.mp my
    unfold f
    omega
  have sub : (res 0 ys).map f ⊆ List.range 25 := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    have := hc x (List.mem_filter.mp hx).1
    apply List.mem_range.mpr
    unfold f
    omega
  have lim := size_subset nod sub
  rw [List.length_map,List.length_range] at lim
  exact lim

private theorem doubleCount (qs : List Pt) :
    nr 0 (D qs) + nr 0 (S qs) ≤ qs.length + nr 0 (rows qs) := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons z qs ih =>
    unfold nr res D S rows at *
    simp only [List.filter_cons,List.map_cons,List.length_cons,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem avoid {xs ys ds ss : List Int} (ax : ParityAxis xs) (ay : ParityAxis ys)
    (cov : Covered xs ys ds ss) (few : ds.length + ss.length ≤ nr 0 ds + nr 0 ss + 4) :
    (∀ x ∈ xs, x % 3 ≠ 0) ∧ (∀ y ∈ ys, y % 3 ≠ 0) := by
  let p : Int → Bool := fun x => x % 3 == 0
  let other := fun l : List Int => l.filter (fun x => !(p x))
  have n (l : List Int) : nr 0 l + (other l).length = l.length :=
    length_partition l p
  apply no_vacant_multiples_of_three (ds := other ds) (ss := other ss) ax ay
  · intro x hx y hy
    by_cases ed : (y-x)%3 = 0
    · exact Or.inl ed
    by_cases es : (y+x)%3 = 0
    · exact Or.inr (Or.inl es)
    right; right
    rcases cov x hx y hy with hd|hs
    · left; exact List.mem_filter.mpr ⟨hd,by simp [p,ed]⟩
    · right; exact List.mem_filter.mpr ⟨hs,by simp [p,es]⟩
  · have hd := n ds
    have hs := n ss
    omega

private theorem incidence {xs ys ds ss : List Int} (ax : ParityAxis xs) (ay : ParityAxis ys)
    (cov : Covered xs ys ds ss) (nx : ∀ x ∈ xs, x % 3 ≠ 0) (ny : ∀ y ∈ ys, y % 3 ≠ 0)
    (i j : Int) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) :
    nr i xs + nr j ys ≤ nr ((j-i)%3) ds + nr ((j+i)%3) ss + 2 := by
  have large {us : List Int} (au : ParityAxis us) (hu : ∀ x ∈ us, x % 3 ≠ 0)
      (k : Int) (hk : k = 1 ∨ k = 2) : 2 ≤ (res k us).length := by
    have h := au.many
    have e := nzLength hu
    have c := axisBound us 1 au
    have d := axisBound us 2 au
    change 2 ≤ nr k us
    rcases hk with hj | hj <;> subst k <;> omega
  unfold nr
  apply two_directions (ax.distinct.sublist List.filter_sublist)
    (ay.distinct.sublist List.filter_sublist) (large ax nx i hi) (large ay ny j hj)
  intro x hx y hy
  obtain ⟨hx,hxi⟩ := List.mem_filter.mp hx
  obtain ⟨hy,hyj⟩ := List.mem_filter.mp hy
  have hix : x % 3 = i := beq_iff_eq.mp hxi
  have hjy : y % 3 = j := beq_iff_eq.mp hyj
  rcases cov x hx y hy with hd|hs
  · left
    exact List.mem_filter.mpr ⟨hd, beq_iff_eq.mpr (show (y-x)%3 = (j-i)%3 by omega)⟩
  · right
    exact List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr (show (y+x)%3 = (j+i)%3 by omega)⟩

private theorem four {xs ys ds ss : List Int} (ax : ParityAxis xs) (ay : ParityAxis ys)
    (cov : Covered xs ys ds ss) (nx : ∀ x ∈ xs, x % 3 ≠ 0) (ny : ∀ y ∈ ys, y % 3 ≠ 0) :
    nr 1 xs + nr 1 ys ≤ nr 0 ds + nr 2 ss + 2 ∧
    nr 2 xs + nr 2 ys ≤ nr 0 ds + nr 1 ss + 2 ∧
    nr 1 xs + nr 2 ys ≤ nr 1 ds + nr 0 ss + 2 ∧
    nr 2 xs + nr 1 ys ≤ nr 2 ds + nr 0 ss + 2 := by
  have h := incidence ax ay cov nx ny
  exact ⟨h 1 1 (Or.inl rfl) (Or.inl rfl), h 2 2 (Or.inr rfl) (Or.inr rfl),
    h 1 2 (Or.inl rfl) (Or.inr rfl), h 2 1 (Or.inr rfl) (Or.inl rfl)⟩

private theorem crossEstimate {i j k l p q u v w z : Nat}
    (d0 : p + u + v = 19) (s0 : q + w + z = 19) (cap : p + q ≤ 29)
    (a : i + k ≤ p + z + 2) (b : j + l ≤ p + w + 2)
    (c : i + l ≤ u + q + 2) (d : j + k ≤ v + q + 2) :
    i + j + (k + l) ≤ 37 ∧
    (i + j + (k + l) = 37 → i + k = p + z + 2 ∧ j + k = v + q + 2) := by
  have h1 : i+j+(k+l)+q ≤ 2*p + 23 := by
    clear c d d0
    omega
  have h2 : i+j+(k+l)+p ≤ 2*q + 23 := by
    clear a b s0
    omega
  constructor
  · clear a b c d d0 s0
    omega
  intro ht
  have fixed : p = 14 ∧ q = 14 := by
    clear a b c d d0 s0
    omega
  constructor
  · clear c d d0
    omega
  · clear a b s0
    omega

private theorem parityFinish {x t y r x1 x2 t1 t2 r1 y1 p z v q : Nat}
    (cols : 37 ≤ x + t) (rws : 37 ≤ y + r)
    (hx : x1+x2 = x) (ht : t1+t2 = t)
    (aa : t+y ≤ 37) (ab : x+r ≤ 37)
    (ac : t+y = 37 → t1+y1 = p+z+2 ∧ t2+y1 = v+q+2)
    (ad : x+r = 37 → x1+r1 = p+z+2 ∧ x2+r1 = v+q+2) : False := by
  have tx : x+t = 37 := by omega
  obtain ⟨a,b⟩ := ac (by omega)
  obtain ⟨c,d⟩ := ad (by omega)
  clear aa ab ac ad cols rws
  omega

/-- General modulo-three obstruction. There are at least 37 vacancies
on each axis, at least 17 in each parity class, and a colour with at
least 34 diagonal labels in total, counting multiplicities, divisible
by three. Distinct rows in a 75-line interval then rule out coverage
on all four products. -/
theorem no_residue_concentration {xs ys ts rs : List Int} {red blue : List Pt}
    (ax : ParityAxis xs) (ay : ParityAxis ys) (at' : ParityAxis ts) (ar : ParityAxis rs)
    (cols : 37 ≤ xs.length + ts.length) (rws : 37 ≤ ys.length + rs.length)
    (cr : red.length = 19) (cb : blue.length = 19)
    (distinct : (rows (red ++ blue)).Nodup)
    (band : ∃ c : Int, ∀ y ∈ rows (red ++ blue), c ≤ y ∧ y ≤ c + 74)
    (cxy : Covered xs ys (D red) (S red)) (ctr : Covered ts rs (D red) (S red))
    (cxr : Covered xs rs (D blue) (S blue)) (cty : Covered ts ys (D blue) (S blue))
    (high : 34 ≤ nr 0 (D red) + nr 0 (S red)) : False := by
  have few : (D red).length + (S red).length ≤ nr 0 (D red) + nr 0 (S red) + 4 := by
    simp only [D,S,List.length_map,cr] at *
    omega
  obtain ⟨nx,ny⟩ := avoid ax ay cxy few
  obtain ⟨nt,nr'⟩ := avoid at' ar ctr few
  have red15 : 15 ≤ nr 0 (rows red) := by
    have h := doubleCount red
    omega
  have blue10 : nr 0 (rows blue) ≤ 10 := by
    have h := rowBound _ distinct band
    have eq : nr 0 (rows (red ++ blue)) = nr 0 (rows red) + nr 0 (rows blue) := by
      simp [nr,res,rows]
    omega
  have cap : nr 0 (D blue) + nr 0 (S blue) ≤ 29 := by
    have h := doubleCount blue
    omega
  have bd := count3 (D blue)
  have bs := count3 (S blue)
  have bl : (D blue).length = 19 := by simp [D,cb]
  have sl : (S blue).length = 19 := by simp [S,cb]
  rw [bl] at bd
  rw [sl] at bs
  obtain ⟨a,b,c,d⟩ := four at' ay cty nt ny
  have nt' := nzLength nt
  have ny' := nzLength ny
  obtain ⟨e,f,g,h⟩ := four ax ar cxr nx nr'
  have nx' := nzLength nx
  have nn := nzLength nr'
  have ca := crossEstimate bd bs cap a b c d
  have cb' := crossEstimate bd bs cap e f g h
  rw [nt',ny'] at ca
  rw [nx',nn] at cb'
  exact parityFinish cols rws nx' nt' ca.1 cb'.1 ca.2 cb'.2

/-- With two colours of size 19, translated vacancy profiles
(19+18,19+18) or (19+19,19+18), diagonal coverage on the four
cross-products and distinct rows, it is impossible for 17 labels
of each direction of the first colour to be multiples of three.
The formal proof derives the four perimeter inequalities from
the actual lists, without any assumptions on moment recovery. -/
theorem no_spacing_three {xs ys ts rs : List Int} {red blue : List Pt}
    (ax : ParityAxis xs) (ay : ParityAxis ys) (at' : ParityAxis ts) (ar : ParityAxis rs)
    (hx : xs.length = 19) (hy : ys.length = 19)
    (ht : ts.length = 18 ∨ ts.length = 19) (hr : rs.length = 18)
    (cr : red.length = 19) (cb : blue.length = 19)
    (distinct : (rows (red ++ blue)).Nodup)
    (band : ∃ c : Int, ∀ y ∈ rows (red ++ blue), c ≤ y ∧ y ≤ c + 74)
    (cxy : Covered xs ys (D red) (S red)) (ctr : Covered ts rs (D red) (S red))
    (cxr : Covered xs rs (D blue) (S blue)) (cty : Covered ts ys (D blue) (S blue))
    (hd : 17 ≤ nr 0 (D red)) (hs : 17 ≤ nr 0 (S red)) : False := by
  exact no_residue_concentration ax ay at' ar (by omega) (by omega) cr cb
    distinct band cxy ctr cxr cty (by omega)

end Spacing
end Queen75
