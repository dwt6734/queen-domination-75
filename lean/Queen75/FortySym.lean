import Queen75.Exceptional
import Queen75.Even

/-!
# Completing a square after removal of one row

Let B be the symmetric part of the nineteen labels. On removing both
h and -h the square is covered by B, so at least seventeen labels are
in B. If B does not cover the original square, a missing pair forces
two unpaired labels. Each can be retained together with its negative
to obtain a symmetric cover of the original square.
-/
namespace Queen75.Forty
open Queen75.Imbalance Queen75.ZI

variable {Z A L B : List Int} {h x y u : Int}

private theorem perm_tight {s t : List Int} (nd : s.Nodup) (sub : s ⊆ t)
    (le : t.length ≤ s.length) : t.Perm s := by
  obtain ⟨v,p⟩ := Even.extraction _ _ nd sub
  have e := p.length_eq
  rw [List.length_append] at e
  rw [List.eq_nil_of_length_eq_zero (show v.length=0 by omega),List.append_nil] at p
  exact p

private theorem centre_mem
    (nz : Z.Nodup) (lz : Z.length=20) (ll : L.length=19)
    (ev : ∀ z ∈ Z, z%2=0)
    (bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37)
    (pa : Z.Perm (h :: A)) (cov : Cover Z A L L) : 0 ∈ L := by
  by_cases hc : 0 ∈ L
  · exact hc
  exfalso
  have na := (List.nodup_cons.mp (pa.nodup nz)).2
  have la := pa.length_eq
  rw [List.length_cons] at la
  have nd : (A.map (fun a => a+a)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact na.imp (by intros; omega)
  have sub : A.map (fun a => a+a) ⊆ L := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have m := cov a (pa.symm.subset (List.mem_cons_of_mem _ ha)) a ha
    rw [Int.sub_self] at m
    exact m.resolve_left hc
  have p := perm_tight nd sub (by rw [List.length_map]; omega)
  have mult (z : Int) (m : z ∈ L) : z%4 = 0 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (p.subset m)
    have := ev a (pa.symm.subset (List.mem_cons_of_mem _ ha))
    omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A (List.length_pos_iff.mp (by omega))
  have ae := ev a (pa.symm.subset (List.mem_cons_of_mem _ ha))
  have residue (z : Int) (hz : z ∈ Z) : z%4 = a%4 := by
    rcases cov z hz a ha with d|s
    · have := mult _ d; omega
    · have := mult _ s; omega
  let f := fun z : Int => (z+37).toNat/4
  have nr : (Z.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply nz.imp_of_mem
    intro x y hx hy ne
    have := bz _ hx
    have := bz _ hy
    have := residue _ hx
    have := residue _ hy
    change (x+37).toNat/4 ≠ (y+37).toNat/4
    omega
  have small : Z.map f ⊆ List.range 19 := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
    have := bz z hz
    rw [List.mem_range]
    unfold f
    omega
  have n := size_subset nr small
  rw [List.length_range,List.length_map,lz] at n
  omega

private def Reach (L : List Int) (x y : Int) := y-x ∈ L ∨ y+x ∈ L

private theorem swap_reach (sym : Symmetric B) (e : Reach B x y) : Reach B y x := by
  rcases e with d|s
  · exact Or.inl (by rw [← Int.neg_sub]; exact sym _ d)
  · exact Or.inr (by rw [Int.add_comm]; exact s)

private theorem neg_reach (e : Reach B x y) : Reach B (-x) y := by
  simpa only [Reach,Int.sub_neg,← Int.sub_eq_add_neg] using Or.symm e

private def common (L : List Int) := L.filter (fun l => L.contains (-l))

private theorem common_mem : x ∈ common L ↔ x ∈ L ∧ -x ∈ L := by
  simp [common]

private theorem common_sym (L : List Int) : Symmetric (common L) := by
  intro x hx
  rw [common_mem,Int.neg_neg]
  exact (common_mem.mp hx).symm

private theorem core_cover (sz : Symmetric Z) (pa : Z.Perm (h :: A)) (cov : Cover Z A L L)
    (hx : x ∈ Z) (hy : y ∈ Z)
    (ax : x ≠ h) (bx : x ≠ -h) (ay : y ≠ h) (by' : y ≠ -h) :
    Reach (common L) x y := by
  have row (z : Int) (hz : z ∈ Z) (ne : z ≠ h) : z ∈ A :=
    (List.mem_cons.mp (pa.subset hz)).resolve_left ne
  have p := cov x hx y (row _ hy ay)
  have q := cov x hx (-y) (row _ (sz _ hy) (by omega))
  have r := cov y hy x (row _ hx ax)
  have s := cov y hy (-x) (row _ (sz _ hx) (by omega))
  rw [show -y-x= -(y+x) by omega, show -y+x= -(y-x) by omega] at q
  rw [show x-y= -(y-x) by omega,Int.add_comm x y] at r
  rw [show -x-y= -(y+x) by omega,show -x+y=y-x by omega] at s
  rw [Reach,common_mem,common_mem]
  rcases p with p|p
  · rcases r with r|r
    · exact .inl ⟨p,r⟩
    · exact q.elim (fun q => .inr ⟨r,q⟩) (fun q => .inl ⟨p,q⟩)
  · rcases s with s|s
    · exact .inr ⟨p,s⟩
    · exact q.elim (fun q => .inr ⟨p,q⟩) (fun q => .inl ⟨s,q⟩)

private theorem edge_complete (sz : Symmetric Z) (pa : Z.Perm (h :: A))
    (cov : Cover Z A L L) (sb : Symmetric B) (sub : common L ⊆ B)
    (all : ∀ z ∈ Z, Reach B h z) : Cover Z Z B B := by
  intro x hx y hy
  by_cases ax : x=h
  · exact ax.symm ▸ all _ hy
  by_cases bx : x= -h
  · exact bx.symm ▸ neg_reach (all _ hy)
  by_cases ay : y=h
  · exact ay.symm ▸ swap_reach sb (all _ hx)
  by_cases by' : y= -h
  · exact by'.symm ▸ swap_reach sb (neg_reach (all _ hx))
  exact Or.imp (fun m => sub m) (fun m => sub m) (core_cover sz pa cov hx hy ax bx ay by')

private theorem core_bound (nz : Z.Nodup) (lz : Z.length=20)
    (sz : Symmetric Z) (pa : Z.Perm (h :: A)) (cov : Cover Z A L L) :
    17 ≤ (common L).length := by
  have nh := symmetric_no_zero nz sz (by rw [lz])
  have hm := pa.symm.subset List.mem_cons_self
  have ne : h ≠ 0 := fun e => nh (e ▸ hm)
  let X := (Z.erase h).erase (-h)
  have nx : X.Nodup := (nz.erase _).erase _
  have lx : X.length = 18 := by
    have em : -h ∈ Z.erase h := (List.mem_erase_of_ne (by omega)).mpr (sz _ hm)
    unfold X
    rw [List.length_erase_of_mem em,List.length_erase_of_mem hm,lz]
  have valid (x : Int) (hx : x ∈ X) : x ∈ Z ∧ x ≠ h ∧ x ≠ -h := by
    have m := List.erase_subset hx
    exact ⟨List.erase_subset m,fun e => nz.not_mem_erase (e ▸ m),
      fun e => (nz.erase h).not_mem_erase (e ▸ hx)⟩
  have c : ZI.Cover X X (common L) (common L) := by
    intro x hx y hy
    obtain ⟨a,b,c⟩ := valid _ hx
    obtain ⟨d,e,f⟩ := valid _ hy
    exact core_cover sz pa cov a d b c e f
  have := Spacing.two_directions nx nx (by omega) (by omega) c
  omega

/-- An uncovered pair on the missing row forces two different labels,
neither accompanied by its negative. -/
private theorem edge_bad (nz : Z.Nodup) (lz : Z.length=20) (sz : Symmetric Z)
    (pa : Z.Perm (h :: A)) (cov : Cover Z A L L) (zero : 0 ∈ L)
    (hx : x ∈ Z) (miss : ¬Reach (common L) h x) :
    x-h ∈ L ∧ -x-h ∈ L ∧ x-h ∉ common L ∧ -x-h ∉ common L := by
  have nh := symmetric_no_zero nz sz (by rw [lz])
  have hm := pa.symm.subset List.mem_cons_self
  have ne : h ≠ 0 := fun e => nh (e ▸ hm)
  have z : 0 ∈ common L := common_mem.mpr ⟨zero,by simpa using zero⟩
  have ax : x ≠ h := fun e => miss (.inl (by rw [e,Int.sub_self]; exact z))
  have bx : x ≠ -h := fun e => miss (.inr (by rw [show x+h=0 by omega]; exact z))
  have row (z : Int) (hz : z ∈ Z) (ne : z ≠ h) : z ∈ A :=
    (List.mem_cons.mp (pa.subset hz)).resolve_left ne
  have p := cov h hm x (row _ hx ax)
  have q := cov h hm (-x) (row _ (sz _ hx) (by omega))
  have r := cov x hx (-h) (row _ (sz _ hm) (by omega))
  rw [show -x+h= -(x-h) by omega] at q
  rw [show -h-x= -x-h by omega,show -h+x=x-h by omega] at r
  have no1 : x-h ∉ common L := fun e => miss (.inl e)
  have no2 : -x-h ∉ common L := fun e =>
    miss (.inr (by rw [show x+h= -(-x-h) by omega]; exact common_sym _ _ e))
  have hit : x-h ∈ L ∧ -x-h ∈ L := by
    rcases r with r|r
    · exact ⟨p.resolve_right (fun e => no2 (common_mem.mpr
        ⟨r,by rw [show -(-x-h)=x+h by omega]; exact e⟩)),r⟩
    · exact ⟨r,q.resolve_right (fun e => no1 (common_mem.mpr ⟨r,e⟩))⟩
  exact ⟨hit.1,hit.2,no1,no2⟩

private def pair (a : Int) (B : List Int) := a :: (-a) :: B

private theorem pair_sym (a : Int) (B : List Int) (sb : Symmetric B) :
    Symmetric (pair a B) := by
  intro t ht
  simp only [pair,List.mem_cons] at ht ⊢
  rcases ht with rfl|rfl|m
  · exact .inr (.inl rfl)
  · exact .inl (by omega)
  · exact .inr (.inr (sb _ m))

private theorem edge_flip (sb : Symmetric B) (e : Reach B h x) : Reach B h (-x) :=
  swap_reach sb (neg_reach (swap_reach sb e))

/-- The given labels suffice unless a single pair of radii forces
the two unpaired labels. In that case either choice gives a completion. -/
theorem almost_square {Z A L : List Int} {h : Int}
    (nz : Z.Nodup) (nl : L.Nodup) (lz : Z.length=20) (ll : L.length=19)
    (sz : Symmetric Z) (ev : ∀ z ∈ Z, z%2=0)
    (bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37)
    (pa : Z.Perm (h :: A)) (cov : Cover Z A L L) :
    (Symmetric L ∧ Cover Z Z L L) ∨
    ∃ x ∈ Z, ∃ B : List Int, Symmetric B ∧ B.length = 17 ∧
      L.Perm ((x-h)::(-x-h)::B) ∧
      Cover Z Z ((x-h)::(-(x-h))::B) ((x-h)::(-(x-h))::B) ∧
      Cover Z Z ((-x-h)::(-(-x-h))::B) ((-x-h)::(-(-x-h))::B) := by
  have nd : (common L).Nodup := nl.sublist List.filter_sublist
  have sub : common L ⊆ L := fun _ m => (common_mem.mp m).1
  by_cases edge : ∀ x ∈ Z, Reach (common L) h x
  · have c := edge_complete sz pa cov (common_sym L) (fun _ m => m) edge
    have := Spacing.two_directions nz nz (by omega) (by omega) c
    have p := perm_tight nd sub (by omega)
    refine Or.inl ⟨fun z hz => sub (common_sym L z (p.subset hz)),?_⟩
    exact fun x hx y hy => (c x hx y hy).imp (fun m => sub m) (fun m => sub m)
  have ex : ∃ x ∈ Z, ¬Reach (common L) h x := by
    apply Classical.byContradiction
    intro no
    exact edge fun x hx => Classical.byContradiction (fun miss => no ⟨x,hx,miss⟩)
  obtain ⟨x,hx,miss⟩ := ex
  have zero := centre_mem nz lz ll ev bz pa cov
  have xb : x ≠ 0 := fun e => symmetric_no_zero nz sz (by rw [lz]) (e ▸ hx)
  obtain ⟨m,n,f,g⟩ := edge_bad nz lz sz pa cov zero hx miss
  have lo := core_bound nz lz sz pa cov
  have np : ((x-h)::(-x-h)::common L).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun he => he.elim (by intro; omega) f,g,nd⟩
  have su : (x-h)::(-x-h)::common L ⊆ L := by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|hm
    · exact m
    · exact n
    · exact sub hm
  have p := perm_tight np su (by rw [List.length_cons,List.length_cons]; omega)
  have lp := p.length_eq
  rw [List.length_cons,List.length_cons] at lp
  have cover (a : Int) (ok : Reach (pair a (common L)) h x) :
      Cover Z Z (pair a (common L)) (pair a (common L)) := by
    have sym := pair_sym a _ (common_sym L)
    have inc : common L ⊆ pair a (common L) :=
      fun _ mh => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mh)
    apply edge_complete sz pa cov sym inc
    intro y hy
    by_cases e : Reach (common L) h y
    · exact Or.imp (fun k => inc k) (fun k => inc k) e
    obtain ⟨hy1,_,hy3,_⟩ := edge_bad nz lz sz pa cov zero hy e
    have test := p.subset hy1
    simp only [List.mem_cons] at test
    rcases test with t|t|t
    · rw [show y=x by omega]
      exact ok
    · rw [show y= -x by omega]
      exact edge_flip sym ok
    · exact (hy3 t).elim
  refine Or.inr ⟨x,hx,common L,common_sym L,by omega,p,
    cover (x-h) (.inl List.mem_cons_self),cover (-x-h) (.inr ?_)⟩
  rw [show x+h= -(-x-h) by omega]
  exact List.mem_cons_of_mem _ List.mem_cons_self

end Queen75.Forty
