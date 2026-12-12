import Queen75.Reflect
import Queen75.Even

/-!
# Reflection on squares of orders 10 and 20

Davies's C.1 follows by applying the column reflection to each axis.
For the equality of the centred axes we use a direct counting argument.
Along an extreme side, assign one signed label to each coordinate except
the upper corner. The assignment is injective and exhausts the labels.
Using the same assignment on both sides identifies the two axes.
-/
namespace Queen75.ZI

def doubled (h : Int) (xs : List Int) := xs.map (fun x => 2*x-h)

structure Square (xs ys ds ss : List Int) (h k : Int) : Prop where
  col : Reflection xs ds ss h
  row : Reflection ys (ds.map Neg.neg) ss k
  axes : (doubled h xs).Perm (doubled k ys)
  labels : (doubled (k-h) ds).Perm (doubled (k+h) ss)
  symX : ∀ z ∈ doubled h xs, -z ∈ doubled h xs
  symY : ∀ z ∈ doubled k ys, -z ∈ doubled k ys
  symD : ∀ z ∈ doubled (k-h) ds, -z ∈ doubled (k-h) ds
  symS : ∀ z ∈ doubled (k+h) ss, -z ∈ doubled (k+h) ss
  ndD : ds.Nodup
  ndS : ss.Nodup

private theorem same_size {xs ys : List Int} (nx : xs.Nodup)
    (sub : xs ⊆ ys) (hl : xs.length = ys.length) : xs.Perm ys := by
  obtain ⟨r,q⟩ := Even.extraction xs ys nx sub
  have l := q.length_eq
  rw [List.length_append] at l
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hr,List.append_nil] at q
  exact q.symm

private theorem maximum {xs : List Int} (p : 0 < xs.length) :
    ∃ a, a ∈ xs ∧ ∀ x ∈ xs, x ≤ a := by
  induction xs with
  | nil => simp at p
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,by simp⟩
    obtain ⟨a,ha,hb⟩ := ih (List.length_pos_iff.mpr h)
    by_cases he : x ≤ a
    · refine ⟨a,List.mem_cons_of_mem _ ha,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact he
      · exact hb z hz
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact Int.le_refl _
      · have := hb z hz; omega

/-- For a fixed maximum A, use the membership of A+z to select a radius.
Its sign is chosen from z, independently of the direction of the edge. -/
private def pick (A : Int) (ds : List Int) (z : Int) : Int :=
  let r := if A+z ∈ ds then A+z else A-z
  if z < 0 then -r else r

private theorem pick_mem {A z : Int} {ds : List Int}
    (sd : ∀ d ∈ ds, -d ∈ ds) (cover : A-z ∈ ds ∨ A+z ∈ ds) :
    pick A ds z ∈ ds := by
  have mem : (if A+z ∈ ds then A+z else A-z) ∈ ds := by
    split
    · assumption
    · exact cover.resolve_right (by assumption)
  unfold pick
  dsimp only
  split
  · exact sd _ mem
  · exact mem

private theorem pick_inj {A x y : Int} {ds : List Int}
    (hx : -A ≤ x ∧ x < A) (hy : -A ≤ y ∧ y < A)
    (h : pick A ds x = pick A ds y) : x=y := by
  let r (z : Int) := if A+z ∈ ds then A+z else A-z
  have alt (z : Int) : r z = A+z ∨ r z = A-z := by
    unfold r
    split <;> simp
  have u := alt x
  have v := alt y
  change (if x<0 then -r x else r x) = (if y<0 then -r y else r y) at h
  split at h <;> split at h <;> omega

private theorem below {xs : List Int} {A z : Int} (nx : xs.Nodup)
    (sx : ∀ x ∈ xs, -x ∈ xs) (top : ∀ x ∈ xs, x ≤ A)
    (hz : z ∈ xs.erase A) : -A ≤ z ∧ z < A := by
  have hm : z ∈ xs := List.erase_subset hz
  have u := top _ hm
  have v := top _ (sx _ hm)
  have ne : z ≠ A := by intro he; subst z; exact nx.not_mem_erase hz
  omega

/-- If the opposite side did not contain A, all n+1 labels would be
distinct. Once A is removed, the remaining n labels form the whole list. -/
private theorem edge {xs ds : List Int} {A : Int} (nx : xs.Nodup)
    (lx : xs.length = ds.length+1) (sx : ∀ x ∈ xs, -x ∈ xs)
    (sd : ∀ d ∈ ds, -d ∈ ds) (top : ∀ x ∈ xs, x ≤ A)
    (cov : ∀ z ∈ xs, A-z ∈ ds ∨ A+z ∈ ds) :
    A ∈ xs ∧ ((xs.erase A).map (pick A ds)).Perm ds ∧ ds.Nodup := by
  have nd : ((xs.erase A).map (pick A ds)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (nx.erase A).imp_of_mem
    intro x y hx hy ne eq
    exact ne (pick_inj (below nx sx top hx) (below nx sx top hy) eq)
  have sub : (xs.erase A).map (pick A ds) ⊆ ds := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
    exact pick_mem sd (cov z (List.erase_subset hz))
  have ha : A ∈ xs := by
    by_cases h : A ∈ xs
    · exact h
    have b := Even.size nd sub
    rw [List.length_map,List.erase_of_not_mem h] at b
    omega
  have p := same_size nd sub (by rw [List.length_map,List.length_erase_of_mem ha]; omega)
  exact ⟨ha,p,p.nodup nd⟩

/-- The final geometric step works for a square of any positive order. -/
theorem centred_square {xs ys ds : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ds) (lx : xs.length = ds.length+1) (ly : ys.length = ds.length+1)
    (sx : ∀ x ∈ xs, -x ∈ xs) (sy : ∀ y ∈ ys, -y ∈ ys) (sd : ∀ d ∈ ds, -d ∈ ds) :
    xs.Perm ys ∧ ds.Nodup := by
  obtain ⟨A,hA,hmax⟩ := maximum (xs := xs ++ ys) (by rw [List.length_append]; omega)
  have tx (x : Int) (hx : x ∈ xs) : x ≤ A := hmax _ (List.mem_append.mpr (.inl hx))
  have ty (y : Int) (hy : y ∈ ys) : y ≤ A := hmax _ (List.mem_append.mpr (.inr hy))
  have alongX (hy : A ∈ ys) := edge nx lx sx sd tx (fun z hz => c z hz A hy)
  have alongY (hx : A ∈ xs) := edge ny ly sy sd ty (by
    intro z hz
    rcases c A hx z hz with d|s
    · left
      rw [← Int.neg_sub]
      exact sd _ d
    · right
      rw [Int.add_comm]
      exact s)
  have ax : A ∈ xs := (List.mem_append.mp hA).elim id (fun h => (alongX h).1)
  obtain ⟨ay,py,nd⟩ := alongY ax
  have px := (alongX ay).2.1
  have sub : xs ⊆ ys := by
    intro x hx
    by_cases h : x = A
    · exact h.symm ▸ ay
    have hx' := (List.mem_erase_of_ne h).mpr hx
    have mem := (px.trans py.symm).subset (List.mem_map_of_mem hx')
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have e := pick_inj (below ny sy ty hy) (below nx sx tx hx') eq
    exact e ▸ List.erase_subset hy
  exact ⟨same_size nx sub (by omega),nd⟩

private theorem doubled_nd (h : Int) (xs : List Int) :
    (doubled h xs).Nodup ↔ xs.Nodup := by
  rw [doubled,List.Nodup,List.pairwise_map]
  constructor <;> intro n <;> apply n.imp <;> intro x y ne <;> omega

private theorem doubled_sym {xs ds ss : List Int} {h : Int} (r : Reflection xs ds ss h) :
    ∀ z ∈ doubled h xs, -z ∈ doubled h xs := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨_,r.2.1 _ hx,by omega⟩

private theorem swap_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) :
    Cover ys xs (ds.map Neg.neg) ss := by
  intro y hy x hx
  rcases c x hx y hy with d|s
  · exact Or.inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact Or.inr (by rwa [Int.add_comm])

private theorem doubled_labels {xs ds ss : List Int} {h : Int} (r : Reflection xs ds ss h)
    (k z : Int) : z ∈ doubled (k-h) ds ↔ z ∈ doubled (k+h) ss := by
  constructor
  · intro hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨_,(r.2.2 _).mp hd,by omega⟩
  · intro hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    have hd : s-h ∈ ds := (r.2.2 _).mpr (by rwa [Int.sub_add_cancel])
    exact List.mem_map.mpr ⟨_,hd,by omega⟩

private theorem doubled_cover {xs ys ds ss : List Int} {h k : Int} (c : Cover xs ys ds ss)
    (r : Reflection xs ds ss h) :
    Cover (doubled h xs) (doubled k ys) (doubled (k-h) ds) (doubled (k-h) ds) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  rcases c x hx y hy with d|s
  · exact Or.inl (List.mem_map.mpr ⟨_,d,by omega⟩)
  · exact Or.inr ((doubled_labels r k _).mpr (List.mem_map.mpr ⟨_,s,by omega⟩))

/-- Davies's Lemma C.1 at the two square orders used here. The integers
h and k equal twice the column and row means, respectively. -/
theorem square {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (l : ds.length = ss.length)
    (n : ds.length = 9 ∨ ds.length = 19)
    (lx : xs.length = ds.length+1) (ly : ys.length = ds.length+1) :
    ∃ h k, Square xs ys ds ss h k := by
  obtain ⟨h,col⟩ := reflect nx ny c l (.inr ⟨n,lx,.inr ly⟩)
  obtain ⟨k,row⟩ := reflect ny nx (swap_cover c) (by simpa) (by
    rw [List.length_map]
    exact .inr ⟨n,ly,.inr lx⟩)
  have sd : ∀ z ∈ doubled (k-h) ds, -z ∈ doubled (k-h) ds := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    have hs := (row.2.2 (-d)).mp (List.mem_map.mpr ⟨d,hd,rfl⟩)
    exact (doubled_labels col k _).mpr (List.mem_map.mpr ⟨_,hs,by omega⟩)
  have sx := doubled_sym col
  have sy := doubled_sym row
  obtain ⟨axes,nd⟩ := centred_square ((doubled_nd _ _).mpr nx) ((doubled_nd _ _).mpr ny)
    (doubled_cover c col) (by simpa [doubled]) (by simpa [doubled]) sx sy sd
  have labs : (doubled (k-h) ds).Perm (doubled (k+h) ss) :=
    same_size nd (fun _ hd => (doubled_labels col k _).mp hd) (by simpa [doubled])
  exact ⟨h,k,col,row,axes,labs,sx,sy,sd,
    (fun _ hs => labs.subset (sd _ (labs.symm.subset hs))),
    (doubled_nd _ _).mp nd,(doubled_nd _ _).mp (labs.nodup nd)⟩

/-- In the original integer coordinates the two axes differ by an integer
translation, even when the individual means are half-integral. -/
theorem Square.translate {xs ys ds ss : List Int} {h k : Int}
    (s : Square xs ys ds ss h k) (p : 0 < xs.length) :
    ∃ t : Int, k-h = 2*t ∧ (xs.map (fun x => x+t)).Perm ys := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.length_pos_iff.mp p)
  obtain ⟨y,_,hy⟩ := List.mem_map.mp
    (s.axes.subset (List.mem_map.mpr ⟨x,hx,rfl⟩))
  refine ⟨y-x,by omega,?_⟩
  have a := s.axes.map (fun z => (z+k)/2)
  have ex : (fun z : Int => (2*z-h+k)/2) = (fun z => z+(y-x)) := by
    funext z
    omega
  have ey : (fun z : Int => (2*z-k+k)/2) = id := by
    funext z
    simp
  simpa only [doubled,List.map_map,Function.comp_def,ex,ey,List.map_id] using a

end Queen75.ZI
