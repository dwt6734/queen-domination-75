import Queen75.Centre
import Queen75.ZDiff
import Queen75.LabelDiff
import Queen75.ReflectRank

/-!
Reflection across a column axis (Davies, Lemmas C.2 and I.1,
and the column symmetry in C.1). Work with the signed elementary
coefficients themselves. At the first order where the reflected data
might disagree, all lower terms in the difference cancel. This avoids
Newton inversion and division by the order.
-/
namespace Queen75.ZI
open Queen75.Unpaired

theorem reflect_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) :
    Cover (xs.map Neg.neg) ys ss ds := by
  intro z hz y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  rcases c x hx y hy with h|h
  · exact Or.inr (by rwa [← Int.sub_eq_add_neg])
  · exact Or.inl (by rwa [Int.sub_neg])

private theorem neg_nd {xs : List Int} (nx : xs.Nodup) :
    (xs.map Neg.neg).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply nx.imp
  intro x y ne
  change -x ≠ -y
  omega

private theorem pow_neg_even (r : Nat) (hr : r%2=0) : (-1:Int)^r = 1 := by
  have e (m : Nat) : (-1:Int)^(2*m) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, Int.pow_succ, Int.pow_succ, ih]
      decide
  exact (show r=2*(r/2) by omega).symm ▸ e (r/2)

private theorem compare_cancel (a b c u v p q k d s : Int)
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (x : b*0-a*u = a*b*c*p*k)
    (y : u-v = b*c*q*d) (z : v-0 = b*c*(-q)*s) :
    p*k+q*(d-s) = 0 := by
  have nab := Int.mul_ne_zero (Int.mul_ne_zero na nb) nc
  apply Int.eq_of_mul_eq_mul_left nab
  rw [Int.mul_zero,Int.mul_add, ← Int.mul_assoc, ← x,
    show a*b*c*(q*(d-s)) = a*(b*c*q*d + b*c*(-q)*s) by
      simp only [Int.mul_assoc,Int.mul_neg,Int.neg_mul,Int.mul_sub,Int.sub_eq_add_neg,Int.mul_add]]
  rw [← y, ← z]
  simp;omega

theorem compare_reflected {xs zs ys ds ss : List Int} {r i j : Nat}
    (nx : xs.Nodup) (nz : zs.Nodup) (ny : ys.Nodup) (cx : Cover xs ys ds ss)
    (cz : Cover zs ys ss ds) (len : ds.length=ss.length) (sz : xs.length=zs.length)
    (px : 0 < xs.length) (py : 0 < ys.length) (hr : 0 < r)
    (hx : ∀ m, m < r → E xs m = E zs m)
    (hd : ∀ m, m < r → E ds m = E ss m)
    (deg : ds.length+ss.length+i+j+2 = xs.length+ys.length+r) :
    (E zs r-E xs r) * coeff ds.length ds.length ((xs.length:Int)-1-i+r) +
    (E ds r-E ss r) * (coeff (ds.length-r) ds.length ((xs.length:Int)-1-i) -
                         coeff ds.length (ds.length-r) ((xs.length:Int)-1-i)) = 0 := by
  have x := grid_diff sz px py hr hx deg
  have pz : 0 < zs.length := by omega
  have y := difference_labels (xs := zs) (ys := ys) (ss := ss)
    (i:=i) (j:=j) len pz py hd (by omega)
  have z := sum_labels (xs := zs) (ys := ys) (ds := ss)
    (i:=i) (j:=j) len.symm pz py (fun m hm => (hd m hm).symm) (by omega)
  rw [test_zero cx, ←len] at x
  rw [←sz,←len] at y
  rw [test_zero cz, ←sz, ←len, ←Int.neg_sub (E ds r) (E ss r)] at z
  exact compare_cancel _ _ _ _ _ _ _ _ _ _ (wt_ne nx px) (wt_ne nz pz)
    (wt_ne ny py) x y z

/-- The grid orders required for the wide and square applications. -/
def Widths (n a b : Nat) := Width n a b ∨ ((n=8 ∨ n=10) ∧ a=n+2 ∧ b=n)

theorem centred_reflect {xs ys ds ss : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (cx : Cover xs ys ds ss) (len : ds.length=ss.length)
    (size : Widths ds.length xs.length ys.length) (ctr : xs.sum = 0) :
    CentredConclusion xs ds ss := by
  let zs := xs.map Neg.neg
  have sz : xs.length = zs.length := by simp [zs]
  have px : 0 < xs.length := by unfold Widths Width at size; omega
  have py : 0 < ys.length := by unfold Widths Width at size; omega
  have ea : xs.length%2 = 0 := by unfold Widths Width at size; omega
  have lt : ds.length < xs.length := by unfold Widths Width at size; omega
  have agree : ∀ r, r < xs.length → E xs r = E zs r ∧ E ds r = E ss r := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hi
      by_cases z : r=0
      · simp [z,E_zero]
      have hr : 1 ≤ r := by omega
      have pz : r=1 ∨ r%2=0 → E zs r - E xs r = 0 := by
        intro o
        unfold zs
        rw [E_neg]
        rcases o with h|h
        · rw [h,E_one,ctr];simp
        · rw [pow_neg_even _ h];simp
      have qz : ds.length < r → E ds r - E ss r = 0 := by
        intro h
        rw [E_hi _ _ h,E_hi ss _ (by omega), Int.sub_self]
      have eq : ∀ i : Nat, i+2+2*ds.length ≤ xs.length+ys.length+r →
          (E zs r-E xs r) * coeff ds.length ds.length ((xs.length:Int)-1-i+r) +
          (E ds r-E ss r) * (coeff (ds.length-r) ds.length ((xs.length:Int)-1-i) -
                             coeff ds.length (ds.length-r) ((xs.length:Int)-1-i)) = 0 := by
        intro i h
        exact compare_reflected (j:=xs.length+ys.length+r-(i+2+2*ds.length))
          nx (neg_nd nx) ny cx (reflect_cover cx) len sz px py hr
          (fun m hm => (ih m hm (by omega)).1) (fun m hm => (ih m hm (by omega)).2)
          (by omega)
      have e := size.elim (fun w => reflect_rank w hr hi pz qz eq)
        (fun w => reflect_rank_small w hr hi pz qz eq)
      exact ⟨(Int.sub_eq_zero.mp e.1).symm,Int.sub_eq_zero.mp e.2⟩
  have mx : ∀ m, m ≤ xs.length → E xs m = E zs m := by
    intro m h
    by_cases l : m < xs.length
    · exact (agree m l).1
    · unfold zs
      rw [E_neg,pow_neg_even m (by omega),Int.one_mul]
  refine ⟨?_,mem_of_E len (fun m hm => (agree m (by omega)).2)⟩
  intro x h
  exact (mem_of_E sz mx (-x)).mpr (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem reflect_general {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (l : ds.length = ss.length)
    (size : Widths ds.length xs.length ys.length) :
    ∃ h, Reflection xs ds ss h := by
  refine translate_centre nx ny (by unfold Widths Width at size; omega) c ?_
  intro X Y D S nX nY c' lx ly ld ls ctr
  apply centred_reflect nX nY c' (by omega) _ ctr
  rwa [lx,ly,ld]

theorem reflect {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (l : ds.length = ss.length)
    (size : Width ds.length xs.length ys.length) :
    ∃ h, Reflection xs ds ss h :=
  reflect_general nx ny c l (.inl size)
end Queen75.ZI
