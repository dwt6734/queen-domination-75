import Queen75.Rect39Elim

/-!
# The row energy obstruction at a vacant origin

The common-label case with the origin vacant forces C to be odd.
The actual column range and the moment identity force C = ±19.
This is enough to contradict the energy of the 75 rows alone.
-/
namespace Queen75.Rect39
open Queen75.ZI Queen75.Imbalance Queen75.Even
set_option maxHeartbeats 2000000

theorem nonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

private theorem sq_nonneg (l : List Int) : 0 ≤ sq l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (nonneg x) ih

private theorem bound_sq {X : List Int} (n : X.Nodup) (p : ∀ x ∈ X, x%2=1)
    (b : ∀ x ∈ X, -37 ≤ x ∧ x ≤ 37) : sq X ≤ 18278 := by
  let odds := (List.range 38).map fun i : Nat => 2*(i:Int)-37
  have s : sq odds = 18278 := by decide +kernel
  have sub : X ⊆ odds := by
    intro x hx
    have := p x hx
    have := b x hx
    exact List.mem_map.mpr ⟨((x+37)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨ys,h⟩ := extraction _ _ n sub
  have e : sq odds = sq (X ++ ys) := perm_sum (h.map fun i => i*i)
  rw [Full.join_sq] at e
  have := sq_nonneg ys
  omega

private theorem small_discrepancy {x c : Int} (h : 19*x=140*c^2)
    (b : x ≤ 18278) (odd : c%2=1) : c^2=361 := by
  have e : c^2 = c*c := by int_ring
  have r : c%19=0 := by
    have tbl : (List.range 19).all (fun i => decide (((i:Int)*i)%19=0 → (i:Int)=0)) = true :=
      by decide +kernel
    have f := of_decide_eq_true (List.all_eq_true.mp tbl (c%19).toNat
      (List.mem_range.mpr (by omega)))
    rw [show ((c%19).toNat:Int)=c%19 by omega] at f
    exact f (by rw [← Int.mul_emod]; omega)
  have l : -57 < c := by
    by_cases u : c ≤ -57
    · have m := Int.mul_nonneg (show 0 ≤ -57-c by omega) (show 0 ≤ 57-c by omega)
      rw [show (-57-c)*(57-c)=c^2-3249 by int_ring] at m
      omega
    omega
  have u : c < 57 := by
    by_cases u : c ≥ 57
    · have m := Int.mul_nonneg (show 0 ≤ c-57 by omega) (show 0 ≤ c+57 by omega)
      rw [show (c-57)*(c+57)=c^2-3249 by int_ring] at m
      omega
    omega
  rcases (show c=19 ∨ c= -19 by omega) with rfl|rfl <;> rfl

variable {X T Y R H J K : List Int}

/-- The common labels used on the 20 by 19 grid all have the
same parity. This follows from the grid alone, by deleting
unusable labels and applying the two-direction bound. -/
theorem Grid.label_parity (g : Grid X T Y R H J K)
    {p q : Int} (px : ∀ x ∈ X, x%2=p) (py : ∀ y ∈ Y, y%2=q) :
    ∀ h ∈ H, h%2 = (p+q)%2 := by
  let f := fun x : Int => x%2 == (p+q)%2
  have c : Cover X Y (H.filter f) (H.filter f) := by
    intro x hx y hy
    have := px x hx
    have := py y hy
    rcases g.xy x hx y hy with h|h
    · exact .inl (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
    · exact .inr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
  have b := Spacing.two_directions g.nx g.ny (by rw [g.lx]; decide) (by rw [g.ly]; decide) c
  rw [g.lx,g.ly] at b
  have := List.length_filter_le f H
  have := g.lh
  have m : (H.filter f).length = H.length := by omega
  exact fun h hh => beq_iff_eq.mp (List.length_filter_eq_length_iff.mp m h hh)

theorem Grid.exact (g : Grid X T Y R H J K) (zero : J.sum = K.sum)
    (vac : 0 ∈ T) :
    (H.sum-Y.sum)^2 = 361 ∧ sq X = 2660 ∧
    19*sq Y = Y.sum^2 + 43320 ∧ 19*sq H = H.sum^2 + 43320 := by
  obtain ⟨p,px,pt⟩ := g.px
  obtain ⟨q,py,_⟩ := g.py
  have odd : p=1 := by have := pt 0 vac; omega
  subst p
  have h := (Full.homogeneous_residues (p := 1+q) (g.label_parity px py)).1
  have y := (Full.homogeneous_residues (p := q) (xs := Y) (by
    intro z hz
    have := py _ hz
    omega)).1
  rw [g.lh] at h
  rw [g.ly] at y
  change H.sum%2 = (19*(1+q))%2 at h
  change Y.sum%2 = (19*q)%2 at y
  have o : (H.sum-Y.sum)%2=1 := by omega
  obtain ⟨a,b,c⟩ := g.elimination zero vac (by omega)
  have u := small_discrepancy a (bound_sq g.nx px g.bx) o
  omega

/-- Squared distances from s/19, multiplied by 19². -/
def mass (s : Int) (l : List Int) := (l.map (fun z => (19*z-s)*(19*z-s))).sum

theorem mass_eq (s : Int) (l : List Int) :
    mass s l = 361 * sq l - 38*s*l.sum + (l.length:Int)*(s*s) := by
  induction l with
  | nil => simp [mass,sq]
  | cons x xs ih =>
    rw [show mass s (x::xs) = (19*x-s)*(19*x-s) + mass s xs by rfl,
        show sq (x::xs) = x*x + sq xs by rfl,
        List.sum_cons,List.length_cons,Int.ofNat_succ,ih]
    int_ring

theorem mass_perm {l m : List Int} (s : Int) (p : l.Perm m) :
    mass s l = mass s m := perm_sum (p.map _)

theorem mass_append (s : Int) (l m : List Int) :
    mass s (l++m) = mass s l + mass s m := by rw [mass,List.map_append,Full.join_sum]; rfl

/-- The actual row energy supplied by a board will contradict this. -/
theorem Grid.energy (g : Grid X T Y R H J K) (zero : J.sum = K.sum)
    (vac : 0 ∈ T) :
    mass Y.sum Y + mass Y.sum R + mass Y.sum H + mass Y.sum J ≤ 3306038 := by
  obtain ⟨c,_,a,b⟩ := g.exact zero vac
  obtain ⟨p,_,e,q⟩ := g.origin zero vac
  have y : mass Y.sum Y = 823080 := by
    rw [mass_eq,g.ly,show ((19:Nat):Int)=19 by rfl,
      show 361*sq Y - 38*Y.sum*Y.sum + 19*(Y.sum*Y.sum) =
        19 * (19*sq Y - Y.sum^2) by int_ring]
    omega
  have h : mass Y.sum H = 829939 := by
    rw [mass_eq,g.lh,show ((19:Nat):Int)=19 by rfl,
      show 361*sq H - 38*Y.sum*H.sum + 19*(Y.sum*Y.sum) =
        19 * (19*sq H - H.sum^2 + (H.sum-Y.sum)^2) by int_ring]
    omega
  have z := mass_perm Y.sum q
  change mass Y.sum H = (19*e-Y.sum)*(19*e-Y.sum) + mass Y.sum R at z
  have := nonneg (19*e-Y.sum)
  rw [mass_perm Y.sum p]
  omega

end Queen75.Rect39
