import Queen75.Exceptional
import Queen75.Even

/-!
# Symmetric wide rectangles (Davies, Lemma C.4)

This is the integer version, with no bound on the rectangle size.
The projected lists below count multiplicity. Their permutation
identities force both boundary projections to be injective and
exclude a diagonal that only touches a corner.
-/
namespace Queen75.ZI

def oddMultiples (m : Nat) (d : Int) :=
  (List.range m).map fun (j : Nat) => (2*(j:Int)+1)*d

def sideImages (ps : List Int) (c : Int) :=
  (ps.map fun p => p-c) ++ (ps.map fun p => c-p)

structure WideSymm (xs ys ls : List Int) (A B : Int) : Prop where
  maxX : A ∈ xs
  maxY : B ∈ ys
  boundX : ∀ x ∈ xs, -A ≤ x ∧ x ≤ A
  boundY : ∀ y ∈ ys, -B ≤ y ∧ y ≤ B
  pos : 0 < B
  gap : B < A
  nd : ls.Nodup
  delta : A-B ∈ ls
  limits : ∀ p ∈ ls, 0 < p → A-B ≤ p ∧ p < A+B
  labels : ls.Perm (sideImages (oddMultiples (ls.length/2) (A-B)) 0)
  rows : ys.Perm (sideImages (oddMultiples (ls.length/2) (A-B)) A)
  columns : xs.Perm (A :: -A :: sideImages (oddMultiples (ls.length/2) (A-B)) B)

/-- In a finite inclusion of equal cardinalities, the list on the
right must also be free of repetitions. -/
private theorem wide_perm {l r : List Int} (hn : l.Nodup) (sub : l ⊆ r)
    (hlen : l.length = r.length) : l.Perm r := by
  obtain ⟨t,ht⟩ := Even.extraction _ _ hn sub
  have eq := ht.length_eq
  rw [List.length_append] at eq
  rw [List.eq_nil_of_length_eq_zero (show t.length=0 by omega), List.append_nil] at ht
  exact ht.symm

private theorem wide_max {l : List Int} (nd : l.Nodup) (sym : ∀ z ∈ l, -z ∈ l)
    (ev : l.length%2 = 0) (pos : 0 < l.length) :
    ∃ A ∈ l, 0 < A ∧ ∀ x ∈ l, -A ≤ x ∧ x ≤ A := by
  letI : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨by intros; omega⟩
  cases h : l.max? with
  | none => exact ((List.length_pos_iff.mp pos) (List.max?_eq_none_iff.mp h)).elim
  | some A =>
    obtain ⟨ha,ub⟩ := (List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
      (by intros; omega) (fun _ _ _ => Int.max_le)).mp h
    have ne : A ≠ 0 := fun he => Imbalance.symmetric_no_zero nd sym ev (he ▸ ha)
    have ab := ub _ (sym _ ha)
    refine ⟨A,ha,by omega,?_⟩
    intro x hx
    have lo := ub _ (sym _ hx)
    exact ⟨by omega,ub _ hx⟩

theorem mem_sideImages {ps : List Int} {c z : Int} :
    z ∈ sideImages ps c ↔ ∃ p ∈ ps, z = p-c ∨ z = c-p := by
  rw [sideImages,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      exact ⟨p,hp,.inl e.symm⟩
    · obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      exact ⟨p,hp,.inr e.symm⟩
  · rintro ⟨p,hp,h|h⟩
    · exact .inl (List.mem_map.mpr ⟨p,hp,h.symm⟩)
    · exact .inr (List.mem_map.mpr ⟨p,hp,h.symm⟩)

private theorem side_length (ps : List Int) (c : Int) :
    (sideImages ps c).length = 2*ps.length := by
  simp only [sideImages, List.length_append, List.length_map]
  omega

private theorem side_perm {ps qs : List Int} (h : ps.Perm qs) (c : Int) :
    (sideImages ps c).Perm (sideImages qs c) :=
  (h.map (fun p => p-c)).append (h.map (fun p => c-p))

private def positiveLabels (ls : List Int) : List Int :=
  ls.filter (fun p => decide (0 < p))

private theorem positive_mem {ls : List Int} {p : Int} :
    p ∈ positiveLabels ls ↔ p ∈ ls ∧ 0 < p := by
  simp [positiveLabels]

private theorem decompose_labels {ls : List Int} (nd : ls.Nodup)
    (sym : ∀ z ∈ ls, -z ∈ ls) (nz : 0 ∉ ls) :
    ls.Perm (sideImages (positiveLabels ls) 0) := by
  have sub : ls ⊆ sideImages (positiveLabels ls) 0 := by
    intro z hz
    have ne : z ≠ 0 := fun he => nz (he ▸ hz)
    apply mem_sideImages.mpr
    by_cases pos : 0 < z
    · exact ⟨z,positive_mem.mpr ⟨hz,pos⟩,.inl (by omega)⟩
    · exact ⟨-z,positive_mem.mpr ⟨sym _ hz,by omega⟩,.inr (by omega)⟩
  have rev : sideImages (positiveLabels ls) 0 ⊆ ls := by
    intro z hz
    obtain ⟨p,hp,e⟩ := mem_sideImages.mp hz
    have hm := (positive_mem.mp hp).1
    rcases e with e|e
    · rwa [show z = p by omega]
    · rw [show z = -p by omega]
      exact sym _ hm
  have np : (positiveLabels ls).Nodup := nd.sublist List.filter_sublist
  have nr : (sideImages (positiveLabels ls) 0).Nodup := by
    rw [sideImages,List.Nodup,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]
      exact np.imp (by intros; omega)
    · rw [List.pairwise_map]
      exact np.imp (by intros; omega)
    · intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      have h1 := (positive_mem.mp hp).2
      have h2 := (positive_mem.mp hq).2
      omega
  exact wide_perm nd sub (Nat.le_antisymm (size_subset nd sub) (size_subset nr rev))

theorem mem_oddMultiples {m : Nat} {d z : Int} :
    z ∈ oddMultiples m d ↔ ∃ j : Nat, j < m ∧ z = (2*(j:Int)+1)*d := by
  simp only [oddMultiples, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,he.symm⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,hj,he.symm⟩

private theorem odd_multiples_nd (m : Nat) {d : Int} (hd : 0 < d) :
    (oddMultiples m d).Nodup := by
  rw [oddMultiples,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hij he
  have equal := Int.eq_of_mul_eq_mul_right (show d ≠ 0 by omega) he
  omega

/-- A nonempty set bounded below by d and closed under descent by
2d above d consists of an initial segment of the odd multiples of d. -/
theorem odd_progression {ps : List Int} {d : Int} (nd : ps.Nodup)
    (hd : 0 < d) (lo : ∀ p ∈ ps, d ≤ p)
    (desc : ∀ p ∈ ps, d < p → p - 2*d ∈ ps) :
    ps.Perm (oddMultiples ps.length d) := by
  have aux (k : Nat) : ∀ p ∈ ps, p ≤ (k:Int) →
      ∃ j : Nat, p = (2*(j:Int)+1)*d ∧ oddMultiples (j+1) d ⊆ ps := by
    induction k with
    | zero =>
      intro p hp _
      have := lo p hp
      omega
    | succ k ih =>
      intro p hp hk
      have := lo p hp
      by_cases eq : p = d
      · subst p
        refine ⟨0,by simp,?_⟩
        intro q hq
        obtain ⟨j,hj,he⟩ := mem_oddMultiples.mp hq
        rw [show j = 0 by omega] at he
        simp only [Int.natCast_zero,Int.mul_zero,Int.zero_add,Int.one_mul] at he
        exact he.symm ▸ hp
      · have down := desc p hp (by omega)
        obtain ⟨j,he,hsub⟩ := ih _ down (by omega)
        have step : p = (2*((j+1:Nat):Int)+1)*d := by
          rw [show 2*((j+1:Nat):Int)+1 = 2*(j:Int)+1+2 by omega,
            Int.add_mul, ← he]
          omega
        refine ⟨j+1,step,?_⟩
        intro q hq
        obtain ⟨i,hi,heq⟩ := mem_oddMultiples.mp hq
        by_cases last : i = j+1
        · rw [last,← step] at heq
          exact heq.symm ▸ hp
        · exact hsub (mem_oddMultiples.mpr ⟨i,by omega,heq⟩)
  apply wide_perm nd _ (by simp [oddMultiples])
  intro p hp
  obtain ⟨j,eq,sub⟩ := aux p.toNat _ hp (by omega)
  have bound := size_subset (odd_multiples_nd (j+1) hd) sub
  rw [oddMultiples,List.length_map,List.length_range] at bound
  exact mem_oddMultiples.mpr ⟨j,bound,eq⟩

/- The rest of the proof uses the two positive extreme coordinates
A and B and the positive half of the common list. -/
private structure Boundary (xs ys ls : List Int) (A B : Int) : Prop where
  cov : Cover xs ys ls ls
  nx : xs.Nodup
  ny : ys.Nodup
  lx : xs.length = ls.length + 2
  ly : ys.length = ls.length
  half : ls.length = 2*(positiveLabels ls).length
  maxX : A ∈ xs
  maxY : B ∈ ys
  boundX : ∀ x ∈ xs, -A ≤ x ∧ x ≤ A
  boundY : ∀ y ∈ ys, -B ≤ y ∧ y ≤ B
  sym : ∀ z ∈ ls, -z ∈ ls
  nz : 0 ∉ ls

section
variable {xs ys ls : List Int} {A B : Int}

/-- A top-row point whose admissible labels are positive is a
projection from the positive half of the list. -/
private theorem top_member (h : Boundary xs ys ls A B) {x : Int} (hx : x ∈ xs)
    (pos : ∀ z ∈ ls, z = B-x ∨ z = B+x → 0 < z) :
    x ∈ sideImages (positiveLabels ls) B := by
  apply mem_sideImages.mpr
  rcases h.cov x hx B h.maxY with hd|hs
  · exact ⟨B-x,positive_mem.mpr ⟨hd,pos _ hd (.inl rfl)⟩,.inr (by omega)⟩
  · exact ⟨B+x,positive_mem.mpr ⟨hs,pos _ hs (.inr rfl)⟩,.inl (by omega)⟩

private theorem wider (h : Boundary xs ys ls A B) : B < A := by
  apply Classical.byContradiction
  intro hab
  have sub : xs ⊆ sideImages (positiveLabels ls) B := by
    intro x hx
    apply top_member h hx
    intro z hz e
    have ne : z ≠ 0 := fun he => h.nz (he ▸ hz)
    have b := h.boundX x hx
    omega
  have sz := size_subset h.nx sub
  rw [h.lx,h.half,side_length] at sz
  omega

/-- All k targets of the rightmost column are among the k projections
from the positive labels. Thus every projection really occurs. -/
private theorem row_perm (h : Boundary xs ys ls A B) (gap : B < A) :
    ys.Perm (sideImages (positiveLabels ls) A) := by
  apply wide_perm h.ny _ (by rw [h.ly, h.half, side_length])
  intro y hy
  apply mem_sideImages.mpr
  have b := h.boundY y hy
  rcases h.cov A h.maxX y hy with hd|hs
  · exact ⟨-(y-A),positive_mem.mpr ⟨h.sym _ hd,by omega⟩,.inr (by omega)⟩
  · exact ⟨y+A,positive_mem.mpr ⟨hs,by omega⟩,.inl (by omega)⟩

private theorem through_right (h : Boundary xs ys ls A B)
    (rows : ys.Perm (sideImages (positiveLabels ls) A)) {p : Int}
    (hp : p ∈ positiveLabels ls) : A-B ≤ p ∧ p ≤ A+B := by
  have tar : p-A ∈ ys := rows.symm.subset (mem_sideImages.mpr ⟨p,hp,.inl rfl⟩)
  have bound := h.boundY _ tar
  omega

/-- All labels lie outside the open interval between -(A-B) and A-B. -/
private theorem label_floor (h : Boundary xs ys ls A B)
    (rows : ys.Perm (sideImages (positiveLabels ls) A)) {z : Int} (hz : z ∈ ls)
    (lo : -(A-B) < z) : A-B ≤ z := by
  by_cases pos : 0 < z
  · exact (through_right h rows (positive_mem.mpr ⟨hz,pos⟩)).1
  have ne : z ≠ 0 := fun he => h.nz (he ▸ hz)
  have bound := through_right h rows (positive_mem.mpr ⟨h.sym _ hz,by omega⟩)
  omega

/-- On the open top edge both possible labels exceed -(A-B). Thus
positive labels again account for every interior target. -/
private theorem column_perm (h : Boundary xs ys ls A B) (gap : B < A)
    (rows : ys.Perm (sideImages (positiveLabels ls) A)) :
    xs.Perm (A :: -A :: sideImages (positiveLabels ls) B) := by
  apply wide_perm h.nx _ (by rw [h.lx, h.half, List.length_cons, List.length_cons, side_length])
  intro x hx
  rw [List.mem_cons, List.mem_cons]
  by_cases left : x = A
  · exact .inl left
  by_cases right : x = -A
  · exact .inr (.inl right)
  refine .inr (.inr (top_member h hx ?_))
  intro z hz e
  have b := h.boundX x hx
  have low := label_floor h rows hz (by omega)
  omega

/-- A label A+B would project to the already counted endpoint A. -/
private theorem strict_upper (h : Boundary xs ys ls A B)
    (rows : ys.Perm (sideImages (positiveLabels ls) A))
    (cols : xs.Perm (A :: -A :: sideImages (positiveLabels ls) B))
    {p : Int} (hp : p ∈ positiveLabels ls) : p < A+B := by
  have b := through_right h rows hp
  have fresh := (List.nodup_cons.mp (h.nx.perm cols)).1
  apply Classical.byContradiction
  intro bad
  apply fresh
  exact List.mem_cons_of_mem _ (mem_sideImages.mpr ⟨p,hp,.inl (by omega)⟩)

private theorem gap_in_labels (h : Boundary xs ys ls A B) (bpos : 0 < B) (gap : B < A)
    (rows : ys.Perm (sideImages (positiveLabels ls) A))
    (cols : xs.Perm (A :: -A :: sideImages (positiveLabels ls) B)) :
    A-B ∈ ls := by
  rcases h.cov A h.maxX B h.maxY with hd|hs
  · rw [show A-B = -(B-A) by omega]
    exact h.sym _ hd
  · have impossible := strict_upper h rows cols (positive_mem.mpr ⟨hs,by omega⟩)
    omega

/-- The two columns assigned to p and q cannot coincide, including
when p=q=B. -/
private theorem no_collision (h : Boundary xs ys ls A B)
    (cols : xs.Perm (A :: -A :: sideImages (positiveLabels ls) B))
    {p q : Int} (hp : p ∈ positiveLabels ls) (hq : q ∈ positiveLabels ls) :
    p - B ≠ B - q := by
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp (h.nx.perm cols)).2).2
  rw [sideImages,List.Nodup,List.pairwise_append] at nd
  exact nd.2.2 (p-B) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    (B-q) (List.mem_map.mpr ⟨q,hq,rfl⟩)

/-- For the cell (delta-B, p-A), the two possible labels are
p-2*delta and p-2*B. The latter would violate the no-collision
condition on the projected columns. -/
private theorem subtract_step (h : Boundary xs ys ls A B) (gap : B < A)
    (rows : ys.Perm (sideImages (positiveLabels ls) A))
    (cols : xs.Perm (A :: -A :: sideImages (positiveLabels ls) B))
    (delta : A-B ∈ ls) (p : Int) (hp : p ∈ positiveLabels ls) (big : A-B < p) :
    p-2*(A-B) ∈ positiveLabels ls := by
  have dp : A-B ∈ positiveLabels ls := positive_mem.mpr ⟨delta,by omega⟩
  have hx : A-B-B ∈ xs := cols.symm.subset
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_sideImages.mpr ⟨A-B,dp,.inl rfl⟩)))
  have hy : p-A ∈ ys := rows.symm.subset (mem_sideImages.mpr ⟨p,hp,.inl rfl⟩)
  rcases h.cov _ hx _ hy with hd|hs
  · rw [show p-A-(A-B-B) = p-2*(A-B) by omega] at hd
    have low := label_floor h rows hd (by omega)
    exact positive_mem.mpr ⟨hd,by omega⟩
  · have lim := strict_upper h rows cols hp
    have neg : 2*B-p ∈ ls := by
      rw [show 2*B-p = -(p-A+(A-B-B)) by omega]
      exact h.sym _ hs
    have low := label_floor h rows neg (by omega)
    exact (no_collision h cols hp (positive_mem.mpr ⟨neg,by omega⟩) (by omega)).elim

end

theorem symmetric_wide {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (cov : Cover xs ys ls ls) (lx : xs.length = ls.length+2) (ly : ys.length = ls.length)
    (ev : ls.length%2 = 0) (pos : 0 < ls.length)
    (sx : ∀ x ∈ xs, -x ∈ xs) (sy : ∀ y ∈ ys, -y ∈ ys) (sl : ∀ l ∈ ls, -l ∈ ls) :
    ∃ A B : Int, WideSymm xs ys ls A B := by
  have nl := (Imbalance.labels_nodup nx ny (by omega) (by omega) cov (by omega)).1
  have nz := Imbalance.symmetric_no_zero nl sl ev
  have lab := decompose_labels nl sl nz
  have half := lab.length_eq
  rw [side_length] at half
  obtain ⟨A,a,_,ab⟩ := wide_max nx sx (by omega) (by omega)
  obtain ⟨B,b,pb,bb⟩ := wide_max ny sy (by omega) (by omega)
  have data : Boundary xs ys ls A B := ⟨cov,nx,ny,lx,ly,half,a,b,ab,bb,sl,nz⟩
  have gap := wider data
  have rows := row_perm data gap
  have cols := column_perm data gap rows
  have delta := gap_in_labels data pb gap rows cols
  have seq : (positiveLabels ls).Perm (oddMultiples (ls.length/2) (A-B)) := by
    rw [show ls.length/2 = (positiveLabels ls).length by omega]
    exact odd_progression (nl.sublist List.filter_sublist) (by omega)
      (fun p hp => (through_right data rows hp).1) (subtract_step data gap rows cols delta)
  refine ⟨A,B,a,b,ab,bb,pb,gap,nl,delta,?_,lab.trans (side_perm seq 0),
    rows.trans (side_perm seq A),cols.trans (.cons A (.cons (-A) (side_perm seq B)))⟩
  intro p hp pp
  have hm := positive_mem.mpr ⟨hp,pp⟩
  exact ⟨(through_right data rows hm).1,strict_upper data rows cols hm⟩

private theorem side_odd_iff {m : Nat} {d c z : Int} :
    z ∈ sideImages (oddMultiples m d) c ↔ ∃ j : Nat, j < m ∧
      (z = (2*(j:Int)+1)*d - c ∨ z = c - (2*(j:Int)+1)*d) := by
  rw [mem_sideImages]
  constructor
  · rintro ⟨p,hp,rel⟩
    obtain ⟨j,hj,rfl⟩ := mem_oddMultiples.mp hp
    exact ⟨j,hj,rel⟩
  · rintro ⟨j,hj,rel⟩
    exact ⟨_,mem_oddMultiples.mpr ⟨j,hj,rfl⟩,rel⟩

theorem WideSymm.label_iff {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    (z : Int) : z ∈ ls ↔ ∃ j : Nat, j < ls.length/2 ∧
      (z = (2*(j:Int)+1)*(A-B) ∨ z = -((2*(j:Int)+1)*(A-B))) := by
  rw [h.labels.mem_iff,side_odd_iff]
  simp only [Int.sub_zero,Int.zero_sub]

theorem WideSymm.row_iff {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    (z : Int) : z ∈ ys ↔ ∃ j : Nat, j < ls.length/2 ∧
      (z = (2*(j:Int)+1)*(A-B) - A ∨ z = A - (2*(j:Int)+1)*(A-B)) := by
  rw [h.rows.mem_iff,side_odd_iff]

theorem WideSymm.column_iff {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    (z : Int) : z ∈ xs ↔ z = A ∨ z = -A ∨ ∃ j : Nat, j < ls.length/2 ∧
      (z = (2*(j:Int)+1)*(A-B) - B ∨ z = B - (2*(j:Int)+1)*(A-B)) := by
  rw [h.columns.mem_iff,List.mem_cons,List.mem_cons,side_odd_iff]

theorem WideSymm.label_dvd {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    {z : Int} (hz : z ∈ ls) : A-B ∣ z := by
  obtain ⟨j,_,e|e⟩ := (h.label_iff z).mp hz
  · exact ⟨2*(j:Int)+1, e.trans (Int.mul_comm _ _)⟩
  · refine ⟨-(2*(j:Int)+1),?_⟩
    rw [Int.mul_neg,Int.mul_comm,e]

theorem WideSymm.label_parity {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    {z : Int} (hz : z ∈ ls) : z%2 = (A-B)%2 := by
  obtain ⟨j,_,e⟩ := (h.label_iff z).mp hz
  rw [Int.add_mul,Int.mul_assoc,Int.one_mul] at e
  omega

theorem WideSymm.row_parity {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    {z : Int} (hz : z ∈ ys) : z%2 = B%2 := by
  obtain ⟨j,_,e⟩ := (h.row_iff z).mp hz
  rw [Int.add_mul,Int.mul_assoc,Int.one_mul] at e
  omega

theorem WideSymm.column_parity {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B)
    {z : Int} (hz : z ∈ xs) : z%2 = A%2 := by
  rcases (h.column_iff z).mp hz with e | e | ⟨j,_,e⟩
  · omega
  · omega
  · rw [Int.add_mul,Int.mul_assoc,Int.one_mul] at e
    omega

theorem WideSymm.last_label {xs ys ls : List Int} {A B : Int} (h : WideSymm xs ys ls A B) :
    ((ls.length:Int)-1)*(A-B) ∈ ls ∧ -(((ls.length:Int)-1)*(A-B)) ∈ ls := by
  have pos := List.length_pos_of_mem h.delta
  have len := h.labels.length_eq
  rw [side_length,oddMultiples,List.length_map,List.length_range] at len
  have index : ls.length/2-1 < ls.length/2 := by omega
  have twice : 2*((ls.length/2-1:Nat):Int)+1 = (ls.length:Int)-1 := by omega
  exact ⟨(h.label_iff _).mpr ⟨_,index,.inl (by rw [twice])⟩,
    (h.label_iff _).mpr ⟨_,index,.inr (by rw [twice])⟩⟩

end Queen75.ZI
