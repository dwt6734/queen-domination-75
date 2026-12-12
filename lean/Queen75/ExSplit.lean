import Queen75.Exceptional

/-!
# The two residue classes of labels in I.6

Both parities of the integer centre can be treated at once. Choose
the grid whose translated columns are even. In either case the
original placement supplies a queen whose translated column is odd,
so its two labels witness both possible classes modulo four.
-/
namespace Queen75.Imbalance
open Queen75.ZI

def part4 (l : List Int) (r : Int) := l.filter fun x => x%4 == r%4

theorem part4_mem {l : List Int} {z r : Int} :
    z ∈ part4 l r ↔ z ∈ l ∧ z%4 = r%4 := by
  simp only [part4,List.mem_filter,beq_iff_eq]

theorem part4_nd {l : List Int} (nd : l.Nodup) (r : Int) : (part4 l r).Nodup :=
  nd.sublist List.filter_sublist

theorem part4_eq (l : List Int) {i j : Int} (h : i%4 = j%4) : part4 l i = part4 l j := by
  unfold part4
  rw [h]

theorem part4_perm {l : List Int} (r : Int) (p : ∀ z ∈ l, z%2 = r%2) :
    (part4 l r ++ part4 l (r+2)).Perm l := by
  have h := List.filter_append_perm (fun z => z%4 == r%4) l
  have h' : l.filter (fun z => !(z%4 == r%4)) = part4 l (r+2) := by
    apply List.filter_congr
    intro z hz
    have := p z hz
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq]
    omega
  rw [h'] at h
  exact h

theorem part4_total {l : List Int} (r : Int) (p : ∀ z ∈ l, z%2 = r%2) :
    (part4 l r).length + (part4 l (r+2)).length = l.length := by
  rw [← List.length_append]
  exact (part4_perm r p).length_eq

theorem part4_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) (i j : Int) :
    Cover (part4 xs i) (part4 ys j) (part4 ds (j-i)) (part4 ss (j+i)) := by
  intro x hx y hy
  obtain ⟨mx,px⟩ := part4_mem.mp hx
  obtain ⟨my,py⟩ := part4_mem.mp hy
  rcases c x mx y my with h|h
  · exact Or.inl (part4_mem.mpr ⟨h,by omega⟩)
  · exact Or.inr (part4_mem.mpr ⟨h,by omega⟩)

/-- The perimeter estimate also applies to products with a singleton
    axis. In that case each label covers at most one square. -/
theorem part4_bound {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ds ss) (ax : 0 < xs.length) (ay : 0 < ys.length) :
    xs.length + ys.length ≤ ds.length + ss.length + 2 := by
  by_cases hx : 2 ≤ xs.length
  · by_cases hy : 2 ≤ ys.length
    · exact Spacing.two_directions nx ny hx hy cov
    obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil ys (List.length_pos_iff.mp ay)
    have s : xs ⊆ ds.map (fun d => y-d) ++ ss.map (fun z => z-y) := by
      intro x mx
      apply List.mem_append.mpr
      rcases cov x mx y my with h|h
      · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
      · exact .inr (List.mem_map.mpr ⟨_,h,by omega⟩)
    have b := size_subset nx s
    rw [List.length_append,List.length_map,List.length_map] at b
    omega
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil xs (List.length_pos_iff.mp ax)
  have s : ys ⊆ ds.map (fun d => d+x) ++ ss.map (fun z => z-x) := by
    intro y my
    apply List.mem_append.mpr
    rcases cov x mx y my with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,h,by omega⟩)
  have b := size_subset ny s
  rw [List.length_append,List.length_map,List.length_map] at b
  omega

/-- When a is odd choose an original EE queen. When a is even choose
    an OO queen. In both cases its translated column is odd. -/
private theorem odd_column {qs : List Cell} {a : Int} (h : FirstAxis qs a) :
    ∃ q ∈ group qs a, q.1%2 = 1 := by
  obtain ⟨_,_,hee,hoo,_⟩ := h.profile
  have p : ∃ q ∈ qs, (q.1:Int)%2 = a%2 ∧ (q.2:Int)%2 = a%2 := by
    by_cases ha : a%2 = 1
    · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil (cellGroup qs 1 1)
        (List.length_pos_iff.mp (by omega))
      simp only [cellGroup,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hq
      exact ⟨q,hq.1,by omega,by omega⟩
    · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil (cellGroup qs 0 0)
        (List.length_pos_iff.mp (by omega))
      simp only [cellGroup,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hq
      exact ⟨q,hq.1,by omega,by omega⟩
  obtain ⟨q,hq,hx,hy⟩ := p
  have hg : q ∈ Spacing.colour qs 0 :=
    List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr (by unfold squareSum; omega)⟩
  refine ⟨Spacing.move (37+a) 37 q,List.mem_map.mpr ⟨q,hg,rfl⟩,?_⟩
  simp only [Spacing.move,Spacing.shift]
  omega

/-- The original labels of one queen suffice to rule out a single
    class of labels, including when each axis uses just one residue. -/
private theorem label_present {qs : List Cell} {a : Int} (h : FirstAxis qs a)
    (r : Int) (hr : r%2 = a%2) : 0 < (part4 (L qs a) r).length := by
  obtain ⟨q,hq,hx⟩ := odd_column h
  have hd : q.2-q.1 ∈ L qs a := List.mem_map.mpr ⟨q,hq,rfl⟩
  have hs : q.2+q.1 ∈ L qs a := (h.same _).mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have := h.pl _ hd
  by_cases h₀ : (q.2-q.1)%4 = r%4
  · exact List.length_pos_of_mem (part4_mem.mpr ⟨hd,h₀⟩)
  · exact List.length_pos_of_mem (part4_mem.mpr ⟨hs,by omega⟩)

private theorem counts {x x' y y' c c' : Nat}
    (sx : 18 ≤ x+x') (sy : 18 ≤ y+y') (tot : 37 ≤ x+x'+y+y')
    (sc : c+c' = 18) (pc : 0 < c) (pc' : 0 < c')
    (b₀ : 0 < x → 0 < y → x+y ≤ c+c+2)
    (b₁ : 0 < x → 0 < y' → x+y' ≤ c'+c'+2)
    (b₂ : 0 < x' → 0 < y → x'+y ≤ c'+c'+2)
    (b₃ : 0 < x' → 0 < y' → x'+y' ≤ c+c+2) : c=9 := by
  by_cases x0 : x=0 <;> by_cases x1 : x'=0 <;>
    by_cases y0 : y=0 <;> by_cases y1 : y'=0 <;> omega

private theorem even_axis_split {xs ys ls : List Int} {r : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys ls ls)
    (lx : 18 ≤ xs.length) (ly : 18 ≤ ys.length) (both : 37 ≤ xs.length + ys.length)
    (ll : ls.length = 18) (px : ∀ x ∈ xs, x%2 = 0)
    (py : ∀ y ∈ ys, y%2 = r%2) (pl : ∀ z ∈ ls, z%2 = r%2)
    (hc : 0 < (part4 ls r).length) (hd : 0 < (part4 ls (r+2)).length) :
    (part4 ls r).length = 9 := by
  have bound (i j k : Int) (m : (j-i)%4 = k%4) (n : (j+i)%4 = k%4)
      (ax : 0 < (part4 xs i).length) (ay : 0 < (part4 ys j).length) :
      (part4 xs i).length + (part4 ys j).length ≤
        (part4 ls k).length + (part4 ls k).length + 2 := by
    have c := part4_cover cov i j
    rw [part4_eq ls m,part4_eq ls n] at c
    exact part4_bound (part4_nd nx i) (part4_nd ny j) c ax ay
  have sx := part4_total 0 px
  rw [Int.zero_add] at sx
  have sy := part4_total r py
  have sc := part4_total r pl
  exact counts (by omega) (by omega) (by omega) (by omega) hc hd
    (bound 0 r r (by omega) (by omega))
    (bound 0 (r+2) (r+2) (by omega) (by omega))
    (bound 2 r (r+2) (by omega) (by omega))
    (bound 2 (r+2) r (by omega) (by omega))

/-- The eighteen common labels split as nine in each of the two
    possible residue classes modulo four. -/
theorem FirstAxis.split {qs : List Cell} {a : Int} (h : FirstAxis qs a)
    (r : Int) (hr : r%2 = a%2) : (part4 (L qs a) r).length = 9 := by
  have pl : ∀ z ∈ L qs a, z%2 = r%2 := fun z hz => (h.pl z hz).trans hr.symm
  have hc := label_present h r hr
  have hd := label_present h (r+2) (by omega)
  by_cases ha : a%2 = 0
  · have := h.xLen
    have := h.yLen
    exact even_axis_split h.nx h.ny h.xy (by omega) (by omega) (by omega) h.lLen
      (fun z hz => (h.px z hz).trans ha)
      (fun z hz => (h.py z hz).trans (by omega)) pl hc hd
  · have := h.cLen
    have := h.dLen
    exact even_axis_split h.nc h.nd h.cd (by omega) (by omega) (by omega) h.lLen
      (by intro z hz; have := h.pc z hz; omega)
      (fun z hz => (h.pd z hz).trans (by omega)) pl hc hd

end Queen75.Imbalance
