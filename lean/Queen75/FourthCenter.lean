import Queen75.Fourth

/-!
# The central case, first reduction

A self-covering set of nine symmetric labels has four positive labels
d, 2d, 3d, 4d. The mixed rectangle then forces d to divide twice every
coordinate of the long axis. This will determine d from the board size.
-/
namespace Queen75.Large.Central
open Queen75.ZI Queen75.Imbalance

def pos (xs : List Int) := (xs.filter (fun z => decide (0 < z))).mergeSort
    (fun a b => decide (a ≤ b))

theorem mem_pos {xs : List Int} {x : Int} : x ∈ pos xs ↔ x ∈ xs ∧ 0 < x := by
  rw [pos,(List.mergeSort_perm _ _).mem_iff,List.mem_filter,decide_eq_true_eq]

theorem sorted_pos {xs : List Int} (nd : xs.Nodup) : (pos xs).Pairwise (· < ·) := by
  let le := fun x y : Int => decide (x ≤ y)
  have np : (pos xs).Nodup :=
    (List.mergeSort_perm _ le).symm.nodup (nd.sublist List.filter_sublist)
  have sorted : (pos xs).Pairwise (fun x y => le x y = true) :=
    List.sorted_mergeSort (le := le) (by simp [le]; intros; omega)
      (by simp [le]; intros; omega) _
  exact (sorted.and np).imp (by rintro x y ⟨hs,ne⟩; have := of_decide_eq_true hs; omega)

private theorem neg_nd {l : List Int} (h : l.Nodup) : (l.map Neg.neg).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp (by intro x y hxy; change -x ≠ -y; omega)

theorem count_pos {xs : List Int} (nd : xs.Nodup) (symm : Symmetric xs)
    (nz : 0 ∉ xs) : 2 * (pos xs).length = xs.length := by
  rw [pos,(List.mergeSort_perm _ _).length_eq]
  let p := fun z : Int => decide (0 < z)
  let a := xs.filter p
  let b := xs.filter (fun z => !p z)
  have ab : a.map Neg.neg ⊆ b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    simp only [p,decide_eq_true_eq] at hp
    exact List.mem_filter.mpr ⟨symm _ hm,by simp [p]; omega⟩
  have ba : b.map Neg.neg ⊆ a := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    have hn : x≠0 := fun h => nz (h ▸ hm)
    simp [p] at hp
    exact List.mem_filter.mpr ⟨symm _ hm,by simp [p]; omega⟩
  have ha := size_subset (neg_nd (nd.sublist List.filter_sublist)) ab
  have hb := size_subset (neg_nd (nd.sublist List.filter_sublist)) ba
  rw [List.length_map] at ha hb
  have h : a.length + b.length = xs.length := length_partition xs p
  change 2 * a.length = xs.length
  change a.length ≤ b.length at ha
  change b.length ≤ a.length at hb
  omega

private theorem four {xs : List Int} (l : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  match xs with
  | [a,b,c,d] => exact ⟨_,_,_,_,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l

theorem five {xs : List Int} (l : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  cases xs with
  | nil => simp at l
  | cons x xs =>
    obtain ⟨a,b,c,d,e⟩ := four (xs := xs) (by simp at l; exact l)
    exact ⟨x,a,b,c,d, by rw [e]⟩

private theorem arithmetic {l : List Int} {a b c d : Int}
    (cov : Cover l l l l)
    (hm : ∀ x, x ∈ l ∧ 0 < x ↔ x=a ∨ x=b ∨ x=c ∨ x=d)
    (ord : a < b ∧ b < c ∧ c < d) :
    b=2*a ∧ c=3*a ∧ d=4*a := by
  have ⟨ma,pa⟩ := (hm a).mpr (by simp)
  have ⟨mb,pb⟩ := (hm b).mpr (by simp)
  have ⟨mc,pc⟩ := (hm c).mpr (by simp)
  have ⟨md,pd⟩ := (hm d).mpr (by simp)
  have diff (x y : Int) (mx : x ∈ l) (my : y ∈ l) (pos : 0 < x) (max : y ≤ d) (xy : x < y) (big : d < x+y) :
      y-x = a ∨ y-x = b ∨ y-x = c := by
    rcases cov x mx y my with h|h
    · have := (hm _).mp ⟨h,by omega⟩
      omega
    · have := (hm _).mp ⟨h,by omega⟩
      omega
  have ha := diff a d ma md pa (by omega) (by omega) (by omega)
  have hb := diff b d mb md pb (by omega) (by omega) (by omega)
  have hc := diff c d mc md pc (by omega) (by omega) (by omega)
  have e : d-a=c ∧ d-b=b ∧ d-c=a := by omega
  have := diff b c mb mc pb (by omega) (by omega) (by omega)
  omega

theorem progression {l : List Int} (nd : l.Nodup) (sy : Symmetric l)
    (z : 0 ∈ l) (len : l.length = 9) (cov : Cover l l l l) :
    ∃ d : Int, 0 < d ∧ ∀ x, x ∈ l ∧ 0 < x ↔ x=d ∨ x=2*d ∨ x=3*d ∨ x=4*d := by
  have er : Symmetric (l.erase 0) := by
    intro x hx
    have ne : x ≠ 0 := fun eq => nd.not_mem_erase (eq ▸ hx)
    exact (List.mem_erase_of_ne (show -x ≠ 0 by omega)).mpr (sy x (List.erase_subset hx))
  have p := count_pos (nd.erase 0) er nd.not_mem_erase
  rw [List.length_erase_of_mem z] at p
  obtain ⟨a,b,c,d,e⟩ := four (xs := pos (l.erase 0)) (by omega)
  have s := sorted_pos (nd.erase 0)
  rw [e] at s
  simp at s
  have mem (x : Int) : x ∈ l ∧ 0 < x ↔ x=a ∨ x=b ∨ x=c ∨ x=d := by
    have h : x ∈ l ∧ 0 < x ↔ x ∈ pos (l.erase 0) := by
      rw [mem_pos]
      exact ⟨fun ⟨hx,p⟩ => ⟨(List.mem_erase_of_ne (by omega : x ≠ 0)).mpr hx,p⟩,
        fun ⟨hx,p⟩ => ⟨List.erase_subset hx,p⟩⟩
    rw [h,e]
    simp
  obtain ⟨eb,ec,ed⟩ := arithmetic cov mem (by omega)
  exact ⟨a, ((mem a).mpr (by simp)).2, by rw [eb,ec,ed] at mem; exact mem⟩

private theorem label_dvd {l : List Int} {d : Int} (sy : Symmetric l)
    (h : ∀ x, x ∈ l ∧ 0 < x ↔ x=d ∨ x=2*d ∨ x=3*d ∨ x=4*d) :
    ∀ y ∈ l, d ∣ y := by
  have f {x} (hx : x ∈ l) (px : 0 < x) : d ∣ x := by
    rcases (h x).mp ⟨hx,px⟩ with rfl|e|e|e
    · exact Int.dvd_refl _
    all_goals rw [e]; exact Int.dvd_mul_left _ _
  intro y hy
  by_cases p : 0 < y
  · exact f hy p
  by_cases z : y = 0
  · rw [z]; exact Int.dvd_zero _
  exact Int.dvd_neg.mp (f (sy _ hy) (by omega))

/-- A pair of non-self-opposite residue classes would give disjoint
diagonal budgets of twelve labels each on a 5 by 9 rectangle. -/
theorem self_opposite {w l f g : List Int} {d : Int}
    (nw : w.Nodup) (sw : Symmetric w) (lw : w.length = 10)
    (nl : l.Nodup) (ll : l.length = 9) (div : ∀ x ∈ l, d ∣ x)
    (square : Cover w w l l) (mixed : Cover w l f g) (budget : f.length+g.length ≤ 20)
    (c : Int) (hc : c ∈ w) : d ∣ 2*c := by
  apply Classical.byContradiction
  intro hn
  let P := fun x => decide (d ∣ x-c)
  let Q := fun a => decide (d ∣ c+a)
  let T := fun b => decide (d ∣ b-c)
  let wp := w.filter P
  let wm := w.filter fun x => !P x
  have spec (x : Int) (hx : x ∈ wm) : d ∣ x+c := by
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    simp [P] at e
    exact div _ ((square _ hc _ m).resolve_left (fun h => e (div _ h)))
  have disj (x : Int) (u : d ∣ x-c) (v : d ∣ x+c) : False :=
    hn ((show x+c-(x-c) = 2*c by omega) ▸ Int.dvd_sub v u)
  have pm : wp.map Neg.neg ⊆ wm := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    simp [P] at e
    refine List.mem_filter.mpr ⟨sw _ m,?_⟩
    simp [P]
    intro h
    exact disj x e (Int.dvd_neg.mp (by rwa [show -(x+c) = -x-c by omega]))
  have mp : wm.map Neg.neg ⊆ wp := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    refine List.mem_filter.mpr ⟨sw _ (List.mem_filter.mp hx).1,?_⟩
    simp [P]
    rw [show -x-c = -(x+c) by omega]
    exact Int.dvd_neg.mpr (spec _ hx)
  have np : wp.Nodup := nw.sublist List.filter_sublist
  have nm : wm.Nodup := nw.sublist List.filter_sublist
  have eq := size_subset (neg_nd np) pm
  have eq' := size_subset (neg_nd nm) mp
  rw [List.length_map] at eq eq'
  have tot : wp.length + wm.length = w.length := length_partition w P
  have cp : Cover wp l (f.filter Q) (g.filter T) := by
    intro x hx y hy
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    simp [P] at e
    rcases mixed _ m _ hy with h|h
    · left
      refine List.mem_filter.mpr ⟨h,?_⟩
      simp [Q]
      rw [show c+(y-x) = y-(x-c) by omega]
      exact Int.dvd_sub (div _ hy) e
    · right
      refine List.mem_filter.mpr ⟨h,?_⟩
      simp [T]
      rw [show y+x-c = y+(x-c) by omega]
      exact Int.dvd_add (div _ hy) e
  have cm : Cover wm l (f.filter fun z => !Q z) (g.filter fun z => !T z) := by
    intro x hx y hy
    have e := spec _ hx
    rcases mixed _ (List.mem_filter.mp hx).1 _ hy with h|h
    · left
      refine List.mem_filter.mpr ⟨h,?_⟩
      simp [Q]
      intro u
      exact disj x (by rw [show x-c=y-(c+(y-x)) by omega]; exact Int.dvd_sub (div _ hy) u) e
    · right
      refine List.mem_filter.mpr ⟨h,?_⟩
      simp [T]
      intro u
      exact disj x (by rw [show x-c=y+x-c-y by omega]; exact Int.dvd_sub u (div _ hy)) e
  have hp := Spacing.two_directions np nl (by omega) (by omega) cp
  have hm := Spacing.two_directions nm nl (by omega) (by omega) cm
  have := length_partition f Q
  have := length_partition g T
  omega

private theorem short_multiples {d x : Int} (hd : 16 ≤ d) (div : d ∣ 2*x)
    (px : 0 < x) (bx : x ≤ 37) :
    x ∈ [d/2,d,3*d/2,2*d] := by
  obtain ⟨k,hk⟩ := div
  have lo : 1 ≤ k := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show 0 ≤ d by omega)
    rw [Int.mul_zero] at this
    omega
  have hi : k ≤ 4 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show 5 ≤ k by omega) (show 0 ≤ d by omega)
    omega
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl <;> simp <;> omega

theorem step_four {w : List Int} {d : Int} (nd : w.Nodup) (sy : Symmetric w)
    (len : w.length = 10) (bw : ∀ x ∈ w, x ≤ 37) (rw : ∀ x ∈ w, x%4 = 2)
    (pd : 0 < d) (rd : d%4 = 0) (div : ∀ x ∈ w, d ∣ 2*x) : d = 4 := by
  have np : (pos w).Nodup := (sorted_pos nd).imp (by intros; omega)
  have lp := count_pos nd sy (symmetric_no_zero nd sy (by omega))
  rcases (show d=4 ∨ d=8 ∨ d=12 ∨ 16 ≤ d by omega) with h|rfl|rfl|hd
  · exact h
  · obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < w.length by omega)
    have := rw _ hx
    have := Int.emod_eq_zero_of_dvd (div _ hx)
    omega
  · have sub : pos w ⊆ [6,18,30] := by
      intro x hx
      obtain ⟨mx,px⟩ := mem_pos.mp hx
      have := rw _ mx
      have := bw _ mx
      have := Int.emod_eq_zero_of_dvd (div _ mx)
      simp
      omega
    have := size_subset np sub
    simp at this
    omega
  · have sub : pos w ⊆ [d/2,d,3*d/2,2*d] := by
      intro x hx
      obtain ⟨mx,px⟩ := mem_pos.mp hx
      exact short_multiples hd (div _ mx) px (bw _ mx)
    have := size_subset np sub
    simp at this
    omega

def labels : List Int := [-16,-12,-8,-4,0,4,8,12,16]
def radii (t : Int) : List Int := [t,t+4,t+8,t+12,t+16]

theorem labels_fixed {w l f g : List Int}
    (nw : w.Nodup) (sw : Symmetric w) (lw : w.length = 10)
    (bw : ∀ x ∈ w, x ≤ 37) (rw : ∀ x ∈ w, x%4 = 2)
    (nl : l.Nodup) (sl : Symmetric l) (ll : l.length = 9)
    (rl : ∀ x ∈ l, x%4 = 0) (z : 0 ∈ l) (self : Cover l l l l)
    (square : Cover w w l l) (mixed : Cover w l f g) (budget : f.length+g.length ≤ 20) :
    l.Perm labels := by
  obtain ⟨d,pd,h⟩ := progression nl sl z ll self
  have rd := rl d ((h d).mpr (by simp)).1
  have div := self_opposite nw sw lw nl ll (label_dvd sl h) square mixed budget
  obtain rfl := step_four nw sw lw bw rw pd rd div
  refine perm_of_subset nl ?_ (by rw [ll]; rfl)
  intro x hx
  have a : 0 < x → x=4 ∨ x=8 ∨ x=12 ∨ x=16 := fun u => (h x).mp ⟨hx,u⟩
  have b : 0 < -x → -x=4 ∨ -x=8 ∨ -x=12 ∨ -x=16 := fun u => (h (-x)).mp ⟨sl _ hx,u⟩
  simp [labels]
  by_cases u : 0 < x
  · have := a u; omega
  by_cases v : 0 < -x
  · have := b v; omega
  omega

theorem consecutive {w : List Int} (nw : w.Nodup) (sw : Symmetric w) (lw : w.length = 10)
    (bw : ∀ x ∈ w, x ≤ 37) (rw : ∀ x ∈ w, x%4 = 2) (square : Cover w w labels labels) :
    ∃ t ∈ ([2,6,10,14,18] : List Int), pos w = radii t := by
  have n := count_pos nw sw (symmetric_no_zero nw sw (by omega))
  obtain ⟨a,b,c,d,e,h⟩ := five (xs := pos w) (by omega)
  have s := sorted_pos nw
  rw [h] at s
  simp at s
  have pr (x : Int) (m : x ∈ [a,b,c,d,e]) : x ∈ w ∧ 0 < x ∧ x ≤ 37 ∧ x%4=2 := by
    obtain ⟨mx,px⟩ := mem_pos.mp (h.symm ▸ m : x ∈ pos w)
    exact ⟨mx,px,bw _ mx,rw _ mx⟩
  have ha := pr a (by simp)
  have hb := pr b (by simp)
  have hc := pr c (by simp)
  have hd := pr d (by simp)
  have he := pr e (by simp)
  have bound (x : Int) (m : x ∈ labels) : x ≤ 16 := by simp [labels] at m; omega
  have span : e-a ≤ 16 := by
    rcases square a ha.1 e he.1 with x|x <;> have := bound _ x <;> omega
  refine ⟨a,?_,?_⟩
  · simp; omega
  · rw [h]
    simp [radii]
    omega

end Queen75.Large.Central
