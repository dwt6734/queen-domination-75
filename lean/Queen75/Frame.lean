import Queen75.Board

/-! An elementary perimeter bound, with no assumptions about independence. -/
namespace Queen75

theorem size_subset {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (h : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    have ha : a ∈ r := h List.mem_cons_self
    have hsub : l ⊆ r.erase a := by
      intro b hb
      have hba : b ≠ a := by rintro rfl; exact hn hb
      exact (List.mem_erase_of_ne hba).mpr (h (List.mem_cons_of_mem _ hb))
    have z := ih hd hsub
    rw [List.length_erase_of_mem ha] at z
    have rp : 0 < r.length := List.length_pos_iff.mpr (by rintro rfl; simp at ha)
    simp only [List.length_cons]
    omega

theorem length_partition {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun a => !(p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter_cons,h] <;> omega

def vacant (n : Nat) (ts : List Nat) := (List.range n).filter fun x => !(ts.contains x)

theorem vacant_mem {n x : Nat} {ts : List Nat} :
    x ∈ vacant n ts ↔ x < n ∧ x ∉ ts := by simp [vacant]

theorem vacant_size (n : Nat) (ts : List Nat) :
    n ≤ ts.length + (vacant n ts).length := by
  have hn := List.nodup_range (n := n)
  have hs : ((List.range n).filter ts.contains).length ≤ ts.length :=
    size_subset (hn.sublist List.filter_sublist) (by
      intro x hx
      exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
  have h := length_partition (List.range n) ts.contains
  rw [List.length_range] at h
  unfold vacant
  omega

theorem extremes {xs : List Nat} (hn : xs.Nodup) (hs : 2 ≤ xs.length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a < b ∧ ∀ x ∈ xs, a ≤ x ∧ x ≤ b := by
  have ne : xs ≠ [] := by rintro rfl; simp at hs
  cases h : xs.min? with
  | none => exact (ne (List.min?_eq_none_iff.mp h)).elim
  | some a =>
    obtain ⟨ha,lo⟩ := (List.min?_eq_some_iff (fun x : Nat => Nat.le_refl x)
      (by intros; omega) (fun _ _ _ => Nat.le_min)).mp h
    cases g : xs.max? with
    | none => exact (ne (List.max?_eq_none_iff.mp g)).elim
    | some b =>
      obtain ⟨hb,hi⟩ := (List.max?_eq_some_iff (fun x : Nat => Nat.le_refl x)
        (by intros; omega) (fun _ _ _ => Nat.max_le)).mp g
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

/-- The two candidate boundary intersections of each line. A value at
a line that misses the rectangle need not be a point of the frame. -/
def endpoints (a b c d : Nat) (q : Cell) : List Cell :=
  [(max a (q.1+c-q.2),max c (q.2+a-q.1)),
   (min b (q.1+d-q.2),min d (q.2+b-q.1)),
   (max a (q.1+q.2-d),min d (q.1+q.2-a)),
   (min b (q.1+q.2-c),max c (q.1+q.2-b))]

theorem endpoint_hit (a b c d x y : Nat) (q : Cell)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (edge : x = a ∨ x = b ∨ y = c ∨ y = d)
    (diag : q.1 + y = x + q.2 ∨ q.1 + q.2 = x + y) :
    (x,y) ∈ endpoints a b c d q := by
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases diag with h | h
  · rcases edge with u|u|u|u
    · left; omega
    · right; left; omega
    · left; omega
    · right; left; omega
  · right; right
    rcases edge with u|u|u|u
    · left; omega
    · right; omega
    · right; omega
    · left; omega

def perimeter (xs ys : List Nat) (a b c d : Nat) :=
  ((xs.map fun x => (x,c)) ++ (xs.map fun x => (x,d))) ++
  ((ys.map fun y => (a,y)) ++ (ys.map fun y => (b,y)))

theorem perimeter_nodup {xs ys : List Nat} {a b c d : Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hab : a < b) (hcd : c < d)
    (hc : c ∉ ys) (hd : d ∉ ys) : (perimeter xs ys a b c d).Nodup := by
  unfold perimeter List.Nodup
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · rw [List.pairwise_map]; exact hx.imp (by simp)
  · rw [List.pairwise_map]; exact hx.imp (by simp)
  · simp [Nat.ne_of_lt hcd]
  · rw [List.pairwise_map]; exact hy.imp (by simp)
  · rw [List.pairwise_map]; exact hy.imp (by simp)
  · simp [Nat.ne_of_lt hab]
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

theorem length_slots (qs : List Cell) (a b c d : Nat) :
    (qs.flatMap (endpoints a b c d)).length = 4 * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have : (endpoints a b c d q).length = 4 := rfl
    omega
end Queen75

namespace Queen75

def GridCovered (xs ys : List Nat) (qs : List Cell) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ∃ q ∈ qs, q.1 + y = x + q.2 ∨ q.1 + q.2 = x + y

/-- For a Cartesian grid the two diagonal directions provide at most
four boundary positions per queen. The lists need not be intervals. -/
theorem grid_bound {xs ys : List Nat} {qs : List Cell}
    (cx : xs.Nodup) (ry : ys.Nodup) (lx : 2 ≤ xs.length) (ly : 2 ≤ ys.length)
    (cov : GridCovered xs ys qs) :
    xs.length + ys.length ≤ 2 * qs.length + 2 := by
  obtain ⟨a,ha,b,hb,ab,ex⟩ := extremes cx lx
  obtain ⟨c,hc,d,hd,cd,ey⟩ := extremes ry ly
  let middle := (ys.erase c).erase d
  have hd' : d ∈ ys.erase c := (List.mem_erase_of_ne (Nat.ne_of_gt cd)).mpr hd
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
  have cover_edge : ∀ x ∈ xs, ∀ y ∈ ys,
      (x = a ∨ x = b ∨ y = c ∨ y = d) →
      (x,y) ∈ qs.flatMap (endpoints a b c d) := by
    intro x hx y hy edge
    obtain ⟨q,hq,hit⟩ := cov x hx y hy
    exact List.mem_flatMap.mpr ⟨q,hq,endpoint_hit a b c d x y q (ex x hx) (ey y hy) edge hit⟩
  have sub : perimeter xs middle a b c d ⊆ qs.flatMap (endpoints a b c d) := by
    intro p hp
    simp only [perimeter, List.mem_append,List.mem_map] at hp
    rcases hp with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩))
    · exact cover_edge x hx c hc (by simp)
    · exact cover_edge x hx d hd (by simp)
    · exact cover_edge a ha y (hm hy) (by simp)
    · exact cover_edge b hb y (hm hy) (by simp)
  have h := size_subset nd sub
  simp only [perimeter, List.length_append, List.length_map, lm, length_slots] at h
  omega

theorem vacancy_grid {n : Nat} {qs : List Cell} (dom : Dominates n qs) :
    GridCovered (vacant n (qs.map Prod.fst)) (vacant n (qs.map Prod.snd)) qs := by
  intro x hx y hy
  obtain ⟨ex,cx⟩ := vacant_mem.mp hx
  obtain ⟨ey,ry⟩ := vacant_mem.mp hy
  exact empty_lines n qs dom x y ex ey cx ry

/-- Ordinary domination. Even queens off the board would obey the bound. -/
theorem frame_bound {n : Nat} {qs : List Cell} (dom : Dominates n qs) :
    n ≤ 2 * qs.length + 1 := by
  have a := vacant_size n (qs.map Prod.fst)
  have b := vacant_size n (qs.map Prod.snd)
  rw [List.length_map] at a b
  by_cases h : n ≤ qs.length + 1
  · omega
  · have z := grid_bound (List.nodup_range.sublist List.filter_sublist)
      (List.nodup_range.sublist List.filter_sublist)
      (by unfold vacant at a; omega) (by unfold vacant at b; omega) (vacancy_grid dom)
    unfold vacant at a b
    omega

theorem lower37 {k : Nat} (h : HasCover 75 k) : 37 ≤ k := by
  obtain ⟨qs,_,hk,dom⟩ := h
  have := frame_bound dom
  omega

theorem vacancies_38 {qs : List Cell} (dom : Dominates 75 qs) (hk : qs.length = 38) :
    let u := (vacant 75 (qs.map Prod.fst)).length
    let v := (vacant 75 (qs.map Prod.snd)).length
    37 ≤ u ∧ 37 ≤ v ∧ u + v ≤ 78 := by
  have a := vacant_size 75 (qs.map Prod.fst)
  have b := vacant_size 75 (qs.map Prod.snd)
  rw [List.length_map] at a b
  have z := grid_bound (List.nodup_range.sublist List.filter_sublist)
      (List.nodup_range.sublist List.filter_sublist)
      (by unfold vacant at a; omega) (by unfold vacant at b; omega) (vacancy_grid dom)
  dsimp
  unfold vacant at *
  omega
end Queen75
