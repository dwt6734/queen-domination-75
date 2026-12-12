import Queen75.Interpolation
import Queen75.Frame

/-!
# Separate lists of diagonal labels (III.1, IV.1)

The lists may have different lengths. Repeated labels and labels missing
the grid are allowed. The perimeter argument and the scaled interpolation
argument both apply directly to lists with multiplicity.
-/
namespace Queen75.Unpaired
open Queen75.Interp

/-- The labels are y-x and y+x. -/
def Covered (xs ys : List Nat) (ds ss : List Int) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, (y : Int) - x ∈ ds ∨ (y : Int) + x ∈ ss

/-! ## Coefficients of products of linear factors -/

/-- Given a coefficient row in increasing powers, multiply by 1 + a z.
The carry p holds the preceding entry in the original row. -/
private def step (a p : Int) : List Int → List Int
  | [] => [a*p]
  | u :: us => (u + a*p) :: step a u us

private def row : List Int → List Int
  | [] => [1]
  | a :: as => step a 0 (row as)

private def entry (as : List Int) (k : Int) : Int :=
  if k < 0 then 0 else (row as).getD k.toNat 0

/-- The coefficient of z^k in (1-z)^d (1+z)^s. -/
def coeff (d s : Nat) (k : Int) : Int :=
  entry (List.replicate d (-1) ++ List.replicate s 1) k

private theorem step_zero (a p : Int) (us : List Int) :
    (step a p us).getD 0 0 = us.getD 0 0 + a*p := by
  cases us <;> simp [step]

private theorem step_next (a p : Int) (us : List Int) (k : Nat) :
    (step a p us).getD (k+1) 0 = us.getD (k+1) 0 + a * us.getD k 0 := by
  induction k generalizing p us with
  | zero =>
    cases us with
    | nil => simp [step]
    | cons u us => rw [step, List.getD_cons_succ, step_zero,
        List.getD_cons_succ, List.getD_cons_zero]
  | succ k ih =>
    cases us with
    | nil => simp [step]
    | cons u us => rw [step, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ, ih]

private theorem entry_nil (k : Int) :
    entry [] k = if k = 0 then 1 else 0 := by
  by_cases z : k = 0
  · subst k
    rfl
  rw [if_neg z]
  by_cases neg : k < 0
  · exact if_pos neg
  rw [entry, if_neg neg, row, show k.toNat = (k-1).toNat+1 by omega,
    List.getD_cons_succ, List.getD_nil]

private theorem entry_cons (a : Int) (as : List Int) (k : Int) :
    entry (a::as) k = entry as k + a * entry as (k-1) := by
  by_cases neg : k < 0
  · simp [entry,neg, show k-1 < 0 by omega]
  by_cases z : k = 0
  · subst k
    simp only [entry, row, show (0 : Int).toNat = 0 by rfl, step_zero]
    simp
  simp only [entry, if_neg neg, if_neg (show ¬ k-1 < 0 by omega), row,
    show k.toNat = (k-1).toNat+1 by omega, step_next]

theorem coeff_zero (k : Int) : coeff 0 0 k = if k = 0 then 1 else 0 :=
  entry_nil k

/-- Multiplication by a difference factor in the leading form. -/
theorem coeff_d (d s : Nat) (k : Int) : coeff (d+1) s k =
    coeff d s k - coeff d s (k-1) := by
  simp only [coeff, List.replicate_succ, List.cons_append, entry_cons, Int.neg_one_mul,
    Int.sub_eq_add_neg]

/-- Multiplication by a sum factor in the leading form. -/
theorem coeff_s (d s : Nat) (k : Int) : coeff d (s+1) k =
    coeff d s k + coeff d s (k-1) := by
  induction d generalizing k with
  | zero =>
    simp only [coeff, List.replicate_zero, List.nil_append, List.replicate_succ,
      entry_cons, Int.one_mul]
  | succ d ih =>
    rw [coeff_d, ih k, ih (k-1), coeff_d, coeff_d]
    omega

/-! ## Scaled interpolation of the covering product -/

private abbrev Line := Int × Int

private def lines (ds ss : List Int) : List Line :=
  (ds.map fun d => (-1,d)) ++ (ss.map fun s => (1,s))

private def product (x y : Int) : List Line → Int
  | [] => 1
  | l :: ls => (y + l.1*x - l.2) * product x y ls

private theorem product_zero (x y : Int) (ls : List Line)
    (h : ∃ l ∈ ls, y + l.1*x = l.2) : product x y ls = 0 := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    obtain ⟨r,hr,hit⟩ := h
    rw [product]
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      rw [hit, Int.sub_self, Int.zero_mul]
    · rw [ih ⟨r,ht,hit⟩, Int.mul_zero]

private def test (xs ys : List Nat) (ls : List Line) (i j : Nat) : Int :=
  eval xs (fun x => eval ys (fun y =>
    (x : Int)^i * (y : Int)^j * product x y ls))

private theorem test_zero {xs ys : List Nat} {ds ss : List Int}
    (cov : Covered xs ys ds ss) : test xs ys (lines ds ss) 0 0 = 0 := by
  apply ev_zero
  intro x hx
  apply ev_zero
  intro y hy
  have h : ∃ l ∈ lines ds ss, (y : Int) + l.1*x = l.2 := by
    rcases cov x hx y hy with hd|hs
    · exact ⟨(-1,(y : Int)-x), List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨_,hd,rfl⟩)), by simp [Int.sub_eq_add_neg]⟩
    · exact ⟨(1,(y : Int)+x), List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨_,hs,rfl⟩)), by simp⟩
  rw [product_zero _ _ _ h, Int.mul_zero]

private theorem test_nil (xs ys : List Nat) (i j : Nat) :
    test xs ys [] i j = eval xs (fun x => (x:Int)^i) * eval ys (fun y => (y:Int)^j) := by
  unfold test
  simp only [product, Int.mul_one, ev_mul]
  rw [Int.mul_comm (eval xs _), ← ev_mul]
  apply congrArg (eval xs)
  funext x
  rw [Int.mul_comm]

private theorem eval_sub (xs : List Nat) (f g : Nat → Int) :
    eval xs (fun x => f x - g x) = eval xs f - eval xs g := by
  have h := ev_add xs f (fun x => -1 * g x)
  rw [ev_mul xs (-1) g] at h
  simpa only [Int.sub_eq_add_neg, Int.neg_one_mul] using h

private theorem expand (x y a b p : Int) (i j : Nat) :
    x^i * y^j * ((y + a*x - b) * p) =
      x^i * y^(j+1) * p + a * (x^(i+1) * y^j * p) - b * (x^i * y^j * p) := by
  simp only [Int.pow_succ, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

private theorem test_cons (xs ys : List Nat) (l : Line) (ls : List Line) (i j : Nat) :
    test xs ys (l :: ls) i j = test xs ys ls i (j+1) +
      l.1 * test xs ys ls (i+1) j - l.2 * test xs ys ls i j := by
  unfold test
  simp only [product, expand, ev_add, eval_sub, ev_mul]

private theorem test_low (xs ys : List Nat) (ls : List Line) (i j : Nat)
    (h : ls.length + i + j + 2 < xs.length + ys.length) :
    test xs ys ls i j = 0 := by
  induction ls generalizing i j with
  | nil =>
    rw [test_nil]
    simp only [List.length_nil] at h
    rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt, Int.zero_mul]
    · rw [ev_low lt, Int.mul_zero]
  | cons l ls ih =>
    rw [List.length_cons] at h
    rw [test_cons, ih i (j+1) (by omega), ih (i+1) j (by omega), ih i j (by omega)]
    simp

private theorem test_top (xs ys : List Nat) (ls : List Line) (i j : Nat) (k : Int)
    (h : ls.length + i + j + 2 = xs.length + ys.length)
    (hk : k + i + 1 = (xs.length:Int)) :
    test xs ys ls i j = wt xs * wt ys * entry (ls.map Prod.fst) k := by
  induction ls generalizing i j k with
  | nil =>
    rw [test_nil, List.map_nil, entry_nil]
    simp only [List.length_nil] at h
    by_cases z : k = 0
    · rw [if_pos z, Int.mul_one, ev_top (show i+1 = xs.length by omega),
          ev_top (show j+1 = ys.length by omega)]
    rw [if_neg z, Int.mul_zero]
    rcases (show i+1 < xs.length ∨ j+1 < ys.length by omega) with lt|lt
    · rw [ev_low lt, Int.zero_mul]
    · rw [ev_low lt, Int.mul_zero]
  | cons l ls ih =>
    rw [List.length_cons] at h
    rw [test_cons, ih i (j+1) k (by omega) hk, ih (i+1) j (k-1) (by omega) (by omega),
      test_low xs ys ls i j (by omega), Int.mul_zero, Int.sub_zero,
      List.map_cons, entry_cons, Int.mul_add, Int.mul_left_comm l.1]

/-- For a tight cover, the coefficient of x^(|xs|-1) y^(|ys|-1) in
the top homogeneous part of the covering product vanishes. -/
theorem tight_coeff {xs ys : List Nat} {ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (px : 0 < xs.length) (py : 0 < ys.length)
    (cov : Covered xs ys ds ss)
    (tight : xs.length + ys.length = ds.length + ss.length + 2) :
    coeff ds.length ss.length ((xs.length:Int)-1) = 0 := by
  have len : (lines ds ss).length = ds.length + ss.length := by simp [lines]
  have ht := test_top xs ys (lines ds ss) 0 0 ((xs.length:Int)-1)
    (by omega) (by omega)
  have sl : (lines ds ss).map Prod.fst =
      List.replicate ds.length (-1) ++ List.replicate ss.length 1 := by
    simp only [lines, List.map_append, List.map_map, Function.comp_def, List.map_const']
  rw [test_zero cov, sl] at ht
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (wt_ne nx px) (wt_ne ny py))
  rw [Int.mul_zero]
  exact ht.symm

/-! ## A perimeter bound for unpaired labels -/

/-- For each label take the two endpoints of the corresponding segment
in the bounding rectangle. If the segment misses the rectangle, both
candidates may be ignored. -/
private def ends (a b c d : Nat) (ds ss : List Int) : List Cell :=
  ((ds.map fun r => ((max (a:Int) (c-r)).toNat, (max (c:Int) (a+r)).toNat)) ++
   (ds.map fun r => ((min (b:Int) (d-r)).toNat, (min (d:Int) (b+r)).toNat))) ++
  ((ss.map fun r => ((max (a:Int) (r-d)).toNat, (min (d:Int) (r-a)).toNat)) ++
   (ss.map fun r => ((min (b:Int) (r-c)).toNat, (max (c:Int) (r-b)).toNat)))

private theorem in_ends {x y a b c d : Nat} {ds ss : List Int}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (edge : x = a ∨ x = b ∨ y = c ∨ y = d)
    (hit : (y:Int)-x ∈ ds ∨ (y:Int)+x ∈ ss) :
    (x,y) ∈ ends a b c d ds ss := by
  simp only [ends, List.mem_append, List.mem_map, Prod.mk.injEq]
  rcases hit with hd|hs
  · left
    rcases edge with e|e|e|e
    · exact .inl ⟨_,hd,by omega⟩
    · exact .inr ⟨_,hd,by omega⟩
    · exact .inl ⟨_,hd,by omega⟩
    · exact .inr ⟨_,hd,by omega⟩
  · right
    rcases edge with e|e|e|e
    · exact .inl ⟨_,hs,by omega⟩
    · exact .inr ⟨_,hs,by omega⟩
    · exact .inr ⟨_,hs,by omega⟩
    · exact .inl ⟨_,hs,by omega⟩

/-- A nonempty a by b grid requires at least a+b-2 labels. -/
theorem frame {xs ys : List Nat} {ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (px : 0 < xs.length) (py : 0 < ys.length)
    (cov : Covered xs ys ds ss) :
    xs.length + ys.length ≤ ds.length + ss.length + 2 := by
  by_cases lx : 2 ≤ xs.length
  case neg =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos px
    have sub : ys ⊆ (ds.map fun r : Int => (r+x).toNat) ++ (ss.map fun r : Int => (r-x).toNat) := by
      intro y hy
      rcases cov x hx y hy with hd|hs
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hd,by omega⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hs,by omega⟩))
    have h := size_subset ny sub
    simp only [List.length_append, List.length_map] at h
    omega
  by_cases ly : 2 ≤ ys.length
  case neg =>
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos py
    have sub : xs ⊆ (ds.map fun r : Int => ((y:Int)-r).toNat) ++ (ss.map fun r : Int => (r-y).toNat) := by
      intro x hx
      rcases cov x hx y hy with hd|hs
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hd,by omega⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hs,by omega⟩))
    have h := size_subset nx sub
    simp only [List.length_append, List.length_map] at h
    omega
  obtain ⟨a,ha,b,hb,ab,ex⟩ := extremes nx lx
  obtain ⟨c,hc,d,hd,cd,ey⟩ := extremes ny ly
  let middle := (ys.erase c).erase d
  have hd' : d ∈ ys.erase c := (List.mem_erase_of_ne (Nat.ne_of_gt cd)).mpr hd
  have lm : middle.length = ys.length - 2 := by
    unfold middle
    rw [List.length_erase_of_mem hd', List.length_erase_of_mem hc]
    omega
  have dm : middle.Nodup := (ny.erase c).erase d
  have hm : middle ⊆ ys :=
    fun _ h => List.erase_subset (List.erase_subset h)
  have m1 : c ∉ middle := fun h => ny.not_mem_erase (List.erase_subset h)
  have m2 : d ∉ middle := (ny.erase c).not_mem_erase
  have nd := perimeter_nodup nx dm ab cd m1 m2
  have cover_edge : ∀ x ∈ xs, ∀ y ∈ ys,
      (x = a ∨ x = b ∨ y = c ∨ y = d) → (x,y) ∈ ends a b c d ds ss :=
    fun x hx y hy edge => in_ends (ex x hx) (ey y hy) edge (cov x hx y hy)
  have sub : perimeter xs middle a b c d ⊆ ends a b c d ds ss := by
    intro p hp
    simp only [perimeter, List.mem_append,List.mem_map] at hp
    rcases hp with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|(⟨y,hy,rfl⟩|⟨y,hy,rfl⟩))
    · exact cover_edge x hx c hc (by simp)
    · exact cover_edge x hx d hd (by simp)
    · exact cover_edge a ha y (hm hy) (by simp)
    · exact cover_edge b hb y (hm hy) (by simp)
  have h := size_subset nd sub
  simp only [perimeter, ends, List.length_append, List.length_map, lm] at h
  omega

/-! ## Applications in the small grids of Parts III and IV -/

/-- The seven strict rectangles of Part IV and their transposes. -/
def strictPairs : List (Nat × Nat) :=
  [(10,9),(9,10),(11,10),(10,11),(11,9),(9,11),(9,8),(8,9),
   (12,9),(9,12),(10,7),(7,10),(9,7),(7,9)]

private def all_nonzero (p : Nat × Nat) : Bool :=
  (List.range (p.1+p.2-1)).all fun d => coeff d (p.1+p.2-2-d) ((p.1:Int)-1) != 0

private theorem strict_table : strictPairs.all all_nonzero = true := by decide +kernel

/-- These rectangles require at least a+b-1 labels in total. -/
theorem strict_frame {xs ys : List Nat} {ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Covered xs ys ds ss)
    (dims : (xs.length,ys.length) ∈ strictPairs) :
    xs.length + ys.length ≤ ds.length + ss.length + 1 := by
  have pos : ∀ p ∈ strictPairs, 0 < p.1 ∧ 0 < p.2 := by decide +kernel
  obtain ⟨px,py⟩ := pos _ dims
  change 0 < xs.length at px
  change 0 < ys.length at py
  have bound := frame nx ny px py cov
  by_cases eq : xs.length + ys.length = ds.length + ss.length + 2
  · have z := tight_coeff nx ny px py cov eq
    have tb := List.all_eq_true.mp strict_table _ dims
    unfold all_nonzero at tb
    have ne := List.all_eq_true.mp tb ds.length (List.mem_range.mpr (by dsimp; omega))
    dsimp at ne
    rw [show xs.length+ys.length-2-ds.length = ss.length by omega, z] at ne
    contradiction
  omega

private def odd_when_zero (p : Nat) : Bool :=
  (List.range (p+p+1)).all fun d => coeff d (p+p-d) (p:Int) != 0 || d%2 == 1

private theorem square_table : (List.range 20).all odd_when_zero = true := by decide +kernel

/-- In tight squares of side at most 20 both directional counts are odd. -/
theorem square_odd {xs ys : List Nat} {ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Covered xs ys ds ss)
    (sq : xs.length = ys.length) (limit : xs.length ≤ 20)
    (tight : xs.length + ys.length = ds.length + ss.length + 2) :
    ds.length % 2 = 1 ∧ ss.length % 2 = 1 := by
  have z := tight_coeff nx ny (by omega) (by omega) cov tight
  have tb := List.all_eq_true.mp square_table (xs.length-1) (List.mem_range.mpr (by omega))
  unfold odd_when_zero at tb
  have e := List.all_eq_true.mp tb ds.length (List.mem_range.mpr (by omega))
  rw [show xs.length-1+(xs.length-1)-ds.length = ss.length by omega,
      show ((xs.length-1:Nat):Int) = (xs.length:Int)-1 by omega, z] at e
  have odd : ds.length%2 = 1 := by simpa using e
  omega

/-- A tight 10 by 8 rectangle forces an even split of the sixteen labels. -/
theorem tight_ten_eight {xs ys : List Nat} {ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Covered xs ys ds ss)
    (dims : (xs.length = 10 ∧ ys.length = 8) ∨ (xs.length = 8 ∧ ys.length = 10))
    (tight : ds.length + ss.length = 16) :
    ds.length = 8 ∧ ss.length = 8 := by
  have z := tight_coeff nx ny (by omega) (by omega) cov (by omega)
  have table : ∀ d : Fin 17, coeff d.val (16-d.val) 9 = 0 ∨
      coeff d.val (16-d.val) 7 = 0 → d.val = 8 := by decide +kernel
  have e := table ⟨ds.length,by omega⟩
  dsimp only at e
  rw [show 16-ds.length = ss.length by omega] at e
  have a : ds.length = 8 := by
    apply e
    rcases dims with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at z
    · exact .inl z
    · exact .inr z
  omega

end Queen75.Unpaired
