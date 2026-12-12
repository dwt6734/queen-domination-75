import Queen75.ZGrid
/-!
Scale the coordinates to centre one axis at zero over the integers.
After reflection, one point and its partner certify that twice the
original mean is an integer. On an axis of a single parity the mean
itself is an integer.
-/
namespace Queen75.ZI

def CentredConclusion (xs ds ss : List Int) :=
  (∀ x ∈ xs, -x ∈ xs) ∧ (∀ d : Int, d ∈ ds ↔ d ∈ ss)

def Reflection (xs ds ss : List Int) (h : Int) :=
  (xs.length:Int) * h = 2*xs.sum ∧
  (∀ x ∈ xs, h-x ∈ xs) ∧ (∀ d : Int, d ∈ ds ↔ d+h ∈ ss)

private def lin (a b x : Int) := a*x+b

private theorem lin_nd {xs : List Int} (n : xs.Nodup) {a : Int} (ha : a ≠ 0)
    (b : Int) : (xs.map (lin a b)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply n.imp
  intro x y ne e
  unfold lin at e
  exact ne (Int.eq_of_mul_eq_mul_left ha (by omega))

private theorem lin_sum (xs : List Int) (a b : Int) :
    (xs.map (lin a b)).sum = a*xs.sum+(xs.length:Int)*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,Int.ofNat_succ]
    simp only [lin,Int.mul_add,Int.add_mul,Int.one_mul]
    omega

private theorem lin_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) (a b : Int) :
    Cover (xs.map (lin a (-b))) (ys.map (lin a 0)) (ds.map (lin a b)) (ss.map (lin a (-b))) := by
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  rcases c x hx y hy with d|s
  · left
    exact List.mem_map.mpr ⟨_,d,by simp only [lin, Int.mul_sub]; omega⟩
  · right
    exact List.mem_map.mpr ⟨_,s,by simp only [lin, Int.mul_add]; omega⟩

private theorem remove_scale {xs ds ss : List Int} {a : Int} (ha : a ≠ 0)
    (h : CentredConclusion (xs.map (lin a (-xs.sum)))
      (ds.map (lin a xs.sum)) (ss.map (lin a (-xs.sum))))
    (he : a = (xs.length:Int)) : ∃ b, Reflection xs ds ss b := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (by intro z; simp [z] at he; omega)
  have pair : ∀ z ∈ xs, ∃ y ∈ xs, a * (z+y) = 2 * xs.sum := by
    intro z hz
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (h.1 _ (List.mem_map_of_mem hz))
    refine ⟨y,hy,?_⟩
    unfold lin at eq
    rw [Int.mul_add]
    omega
  obtain ⟨y,hy,eq⟩ := pair x hx
  refine ⟨x+y,by rw [← he]; exact eq,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,e⟩ := pair z hz
    have eg := Int.eq_of_mul_eq_mul_left ha (e.trans eq.symm)
    rw [show x+y-z=u by omega]
    exact hu
  · intro d
    have cross : lin a xs.sum d = lin a (-xs.sum) (d+(x+y)) := by
      unfold lin
      rw [Int.mul_add,eq]
      omega
    constructor
    · intro m
      have mem := (h.2 _).mp (List.mem_map_of_mem (f := lin a xs.sum) m)
      rw [cross] at mem
      obtain ⟨s,hs,e⟩ := List.mem_map.mp mem
      unfold lin at e
      have z := Int.eq_of_mul_eq_mul_left ha (show a*s=a*(d+(x+y)) by omega)
      exact z ▸ hs
    · intro m
      have mem := List.mem_map_of_mem (f := lin a (-xs.sum)) m
      rw [← cross] at mem
      obtain ⟨u,hu,e⟩ := List.mem_map.mp ((h.2 _).mpr mem)
      unfold lin at e
      have z := Int.eq_of_mul_eq_mul_left ha (show a*u=a*d by omega)
      exact z ▸ hu

theorem translate_centre {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (px : 0 < xs.length) (c : Cover xs ys ds ss)
    (centered : ∀ {X Y D S : List Int}, X.Nodup → Y.Nodup → Cover X Y D S →
      X.length=xs.length → Y.length=ys.length → D.length=ds.length → S.length=ss.length →
      X.sum = 0 → CentredConclusion X D S) : ∃ b, Reflection xs ds ss b := by
  have a : (xs.length:Int) ≠ 0 := by omega
  refine remove_scale a (centered (lin_nd nx a _) (lin_nd ny a _)
    (lin_cover c _ _) (by simp) (by simp) (by simp) (by simp) ?_) rfl
  rw [lin_sum,Int.mul_neg,Int.add_right_neg]

theorem Reflection.integral {xs ds ss : List Int} {h : Int} (r : Reflection xs ds ss h)
    (px : 0 < xs.length) (par : ∀ x ∈ xs, ∀ y ∈ xs, x%2 = y%2) :
    ∃ t : Int, h=2*t ∧ (xs.length:Int)*t = xs.sum := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.length_pos_iff.mp px)
  have congr := par x hx (h-x) (r.2.1 x hx)
  have eq : h = 2*(h/2) := by omega
  have z := r.1
  rw [eq,Int.mul_left_comm] at z
  exact ⟨h/2,eq,by omega⟩

end Queen75.ZI
