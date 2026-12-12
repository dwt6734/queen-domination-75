import Queen75.Eq19Coupled

/-!
# A residue obstruction with a repeated row

One repeated row raises the joint zero-residue budget from 25 to
26. In the equality case the second colour has 15 labels in each
central class. All four perimeter inequalities become equalities.
The top interpolation coefficient then forces the two row classes
to have the same size, impossible on a nineteen-element axis.
-/

namespace Queen75.Eq19
open Spacing ZI
open Unpaired (coeff)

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

private theorem shifted_axis {ts : List Nat} {i : Nat} (a : Int)
    (h : 17 ≤ (linesOf ts i).length) : ParityAxis ((linesOf ts i).map (shift a)) := by
  have h0 : (linesOf ts i).Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨?_,by simpa using h,⟨-a,?_⟩,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    exact h0.imp (by intro x y hxy; unfold shift; omega)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have hu' := (vacant_mem.mp (List.mem_filter.mp hu).1).1
    unfold shift
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    simp only [linesOf,byParity,List.mem_filter,beq_iff_eq,id_eq] at hu hv
    unfold shift
    omega

private theorem shifted_cover {qs : List Cell} (dom : Dominates 75 qs) (a b : Int)
    (i j : Nat) :
    let group := (colour qs ((i+j)%2)).map (move a b)
    Covered ((linesOf (qs.map Prod.fst) i).map (shift a))
      ((linesOf (qs.map Prod.snd) j).map (shift b)) (D group) (S group) := by
  intro group x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨q,hq,hit⟩ := subgrid_colour (vacancy_grid dom) i j u hu v hv
  have m : move a b q ∈ group := List.mem_map.mpr ⟨q,hq,rfl⟩
  rcases hit with d|s
  · left
    exact List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩
  · right
    exact List.mem_map.mpr ⟨_,m,by simp only [move,shift]; omega⟩

private theorem colour_perm (qs : List Cell) :
    (colour qs 0 ++ colour qs 1).Perm qs := by
  have h : (fun q => !(squareSum q % 2 == 0)) = (fun q => squareSum q % 2 == 1) := by
    funext q
    have hi : squareSum q % 2 = 0 ∨ squareSum q % 2 = 1 := by omega
    rcases hi with hi|hi <;> simp [hi]
  have p := List.filter_append_perm (fun q => squareSum q % 2 == 0) qs
  rw [h] at p
  exact p

private theorem coefficient {x y d s : Nat} (hx : 6≤x ∧ x≤13) (_hy : 6≤y ∧ y≤13)
    (balance : x+y=d+s+2)
    (counts : (d=15 ∧ s≤4) ∨ (s=15 ∧ d≤4))
    (zero : coeff d s ((x:Int)-1) = 0) : x=y := by
  have tab : ∀ a ∈ List.range 8, ∀ b ∈ List.range 5,
      (coeff 15 b (↑a+5) = 0 ∨ coeff b 15 (↑a+5) = 0) → 2*(a+6)=b+17 := by
    decide +kernel
  have eq : (x:Int)-1 = ↑(x-6:Nat)+5 := by omega
  rw [eq] at zero
  rcases counts with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have := tab (x-6) (List.mem_range.mpr (by omega)) s (List.mem_range.mpr (by omega)) (.inl zero)
    omega
  · have := tab (x-6) (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega)) (.inr zero)
    omega

private theorem equal_sides {xs ys ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ds ss)
    (hx : 6≤xs.length ∧ xs.length≤13) (hy : 6≤ys.length ∧ ys.length≤13)
    (balance : xs.length+ys.length=ds.length+ss.length+2)
    (counts : (ds.length=15 ∧ ss.length≤4) ∨ (ss.length=15 ∧ ds.length≤4)) :
    xs.length=ys.length := by
  apply coefficient hx hy balance counts
  have h := test_top xs ys ds ss 0 0 ((xs.length:Int)-1) (by omega) (by omega)
  rw [test_zero cov] at h
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx (by omega)) (wt_ne ny (by omega)))
  rw [Int.mul_zero]
  exact h.symm

private theorem cut {xs ys ds ss : List Int} (c : Covered xs ys ds ss)
    (i j : Int) : Cover (res i xs) (res j ys) (res ((j-i)%3) ds) (res ((j+i)%3) ss) := by
  intro x hx y hy
  obtain ⟨hx,hxi⟩ := List.mem_filter.mp hx
  obtain ⟨hy,hyj⟩ := List.mem_filter.mp hy
  have hix : x % 3 = i := beq_iff_eq.mp hxi
  have hjy : y % 3 = j := beq_iff_eq.mp hyj
  rcases c x hx y hy with hd|hs
  · left
    exact List.mem_filter.mpr ⟨hd,beq_iff_eq.mpr (by omega)⟩
  · right
    exact List.mem_filter.mpr ⟨hs,beq_iff_eq.mpr (by omega)⟩

private theorem tight {xs ys ds ss : List Int} (ax : ParityAxis xs) (ay : ParityAxis ys)
    (lx : xs.length=19) (ly : ys.length=19) (ld : ds.length=19) (ls : ss.length=19)
    (nx : ∀ x ∈ xs, x%3 ≠ 0) (ny : ∀ y ∈ ys, y%3 ≠ 0)
    (cov : Covered xs ys ds ss) (low : nr 0 ds + nr 0 ss ≤ 30) : False := by
  have xd := count3 ds
  have xs' := count3 ss
  have xx := nzLength nx
  have yy := nzLength ny
  have h := incidence ax ay cov nx ny
  have a : nr 1 xs + nr 1 ys ≤ nr 0 ds + nr 2 ss + 2 := h 1 1 (.inl rfl) (.inl rfl)
  have b : nr 2 xs + nr 2 ys ≤ nr 0 ds + nr 1 ss + 2 := h 2 2 (.inr rfl) (.inr rfl)
  have c : nr 1 xs + nr 2 ys ≤ nr 1 ds + nr 0 ss + 2 := h 1 2 (.inl rfl) (.inr rfl)
  have d : nr 2 xs + nr 1 ys ≤ nr 2 ds + nr 0 ss + 2 := h 2 1 (.inr rfl) (.inl rfl)
  have d0 : nr 0 ds = 15 := by omega
  have s0 : nr 0 ss = 15 := by omega
  have := axisBound xs 1 ax
  have := axisBound xs 2 ax
  have := axisBound ys 1 ay
  have := axisBound ys 2 ay
  have q1 : Cover (res 1 xs) (res 1 ys) (res 0 ds) (res 2 ss) := cut cov 1 1
  have q2 : Cover (res 1 xs) (res 2 ys) (res 1 ds) (res 0 ss) := cut cov 1 2
  unfold nr at *
  have e := equal_sides (xs := res 1 xs) (ys := res 1 ys) (ax.distinct.sublist List.filter_sublist)
    (ay.distinct.sublist List.filter_sublist) q1 (by omega) (by omega) (by omega)
    (.inl ⟨d0,by omega⟩)
  have f := equal_sides (xs := res 1 xs) (ys := res 2 ys) (ax.distinct.sublist List.filter_sublist)
    (ay.distinct.sublist List.filter_sublist) q2 (by omega) (by omega) (by omega)
    (.inr ⟨s0,by omega⟩)
  omega

private theorem budget {qs : List Cell} (h : Board qs) (p q : Int) :
    score qs 0 p q + score qs 1 p q ≤ 64 := by
  let l := (colour qs 0).map (move p q)
  let r := (colour qs 1).map (move p q)
  have len : l.length = 19 := by simp [l,h.size 0 (by decide)]
  have len' : r.length = 19 := by simp [r,h.size 1 (by decide)]
  have p' : (rows l ++ rows r).Perm ((qs.map Prod.snd).map (shift q)) := by
    have v := ((colour_perm qs).map Prod.snd).map (shift q)
    simpa [List.map_append,List.map_map,Function.comp_def,rows,l,r,move] using v
  obtain ⟨z,ts,_,_,nd,eq⟩ := h.repeats.2
  have nd' : (ts.map (shift q)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intro x y hxy; unfold shift; omega)
  have b := rowBound (ts.map (shift q)) nd' (by
    refine ⟨-q,?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (eq.symm.subset (List.mem_cons_of_mem z hj))
    have := (h.legal.2 _ hu).2
    unfold shift
    omega)
  have t := ((p'.trans (eq.map (shift q))).filter (fun x => x%3 == 0)).length_eq
  rw [List.map_cons,List.filter_cons,List.filter_append,List.length_append] at t
  have lt : nr 0 (rows l) + nr 0 (rows r) ≤ 26 := by
    unfold nr res at *
    split at t <;> (try rw [List.length_cons] at t) <;> omega
  change nr 0 (D l)+nr 0 (S l)+(nr 0 (D r)+nr 0 (S r)) ≤ 64
  have := doubleCount l
  have := doubleCount r
  omega

theorem Board.no_three (h : Board qs) (p q : Int) : score qs 1 p q ≤ 33 := by
  have a := h.x 0 (by decide)
  have b := h.x 1 (by decide)
  have c := h.y 0 (by decide)
  have d := h.y 1 (by decide)
  unfold Four.cols at a b
  unfold Four.rows at c d
  have x := shifted_axis p (Nat.le_trans (by decide : 17≤19) (Nat.le_of_eq b.symm))
  have y := shifted_axis q (Nat.le_trans (by decide : 17≤19) (Nat.le_of_eq d.symm))
  have z := shifted_axis p (Nat.le_trans (by decide : 17≤19) (Nat.le_of_eq a.symm))
  have w := shifted_axis q (Nat.le_trans (by decide : 17≤19) (Nat.le_of_eq c.symm))
  have l := h.size 1 (by decide)
  have l' := h.size 0 (by decide)
  have cap := budget h p q
  apply Nat.le_of_not_lt
  intro hi
  have lo : score qs 0 p q ≤ 30 := by omega
  let gs := (colour qs 1).map (move p q)
  have few : (D gs).length + (S gs).length ≤ nr 0 (D gs) + nr 0 (S gs) + 4 := by
    change 33 < nr 0 (D gs) + nr 0 (S gs) at hi
    have ld : (D gs).length = 19 := by simp [D,gs,l]
    have ls : (S gs).length = 19 := by simp [S,gs,l]
    omega
  have cv := shifted_cover h.dominates p q
  have nx := (avoid x w (cv 1 0) few).1
  have ny := (avoid z y (cv 0 1) few).2
  apply tight x y (by simp [b]) (by simp [d]) _ _ nx ny (cv 1 1) lo
  · exact ((List.length_map _).trans ((List.length_map _).trans l'))
  · exact ((List.length_map _).trans ((List.length_map _).trans l'))

end Queen75.Eq19
