import Queen75.UnequalSparseCheck
import Queen75.IntRing

/-!
## Recovering a sparse nine-point axis from its first four moments

Sort the candidates by decreasing absolute value.  Once the candidates
are bounded by absolute value A, the remaining second and fourth moments
satisfy 0 ≤ k ≤ n A² and 0 ≤ l ≤ k A².  This bounds the search using
only exact integer comparisons.
-/
namespace Queen75.Unequal
open Queen75.Even Queen75.ZI
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Sparse

private theorem admitPoint (h x : Int) (p : x%2=h%2) (b : x.natAbs ≤ 37) :
    x ∈ domain h := by
  have chk : (List.range 75).all (fun t =>
      domain ((t:Int)-37) |>.contains ((t:Int)-37)) = true := by decide +kernel
  have m := List.contains_iff_mem.mp (List.all_eq_true.mp chk (x+37).toNat
    (List.mem_range.mpr (by omega)))
  rw [show ((x+37).toNat:Int)-37 = x by omega] at m
  unfold domain at m ⊢
  rwa [p] at m

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Int.mul_nonneg p p
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem bounds (m : Int) (xs : List Int) (b : ∀ x ∈ xs, x*x ≤ m) :
    0 ≤ sq xs ∧ 0 ≤ fourth xs ∧ sq xs ≤ (xs.length:Int)*m ∧ fourth xs ≤ sq xs*m := by
  induction xs with
  | nil => simp [sq,fourth]
  | cons x xs ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (fun y hy => b y (.tail _ hy))
    have p := square_nonneg x
    have q := square_nonneg (x*x)
    have t := b x (.head _)
    have u := Int.mul_le_mul_of_nonneg_left t p
    rw [show sq (x::xs) = x*x+sq xs by simp [sq],
      show fourth (x::xs) = x^4+fourth xs by simp [fourth],
      show x^4=x*x*(x*x) by int_ring,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,Int.add_mul]
    omega

private theorem walk_step {xs zs : List Int} {z : Int}
    (ord : (z::zs).Pairwise (fun a b => b*b ≤ a*a)) (sub : xs.Sublist (z::zs))
    (f : List Int → Bool) (acc : List Int) {n : Nat} (len : xs.length = n+1)
    (ok : walk f (z::zs) (n+1) (sq xs) (fourth xs) acc = true) :
    walk f zs n (sq xs-z*z) (fourth xs-z^4) (z::acc) = true ∧
    walk f zs (n+1) (sq xs) (fourth xs) acc = true := by
  have b : ∀ x ∈ xs, x*x ≤ z*z := by
    intro x hx
    rcases List.mem_cons.mp (sub.subset hx) with rfl|h
    · omega
    · exact (List.pairwise_cons.mp ord).1 _ h
  have lim := bounds _ xs b
  rw [len,Int.ofNat_succ] at lim
  rw [walk,if_neg (by omega)] at ok
  exact Bool.and_eq_true_iff.mp ok

private theorem walk_sound {xs ys : List Int} (sub : xs.Sublist ys)
    (ord : ys.Pairwise (fun a b => b*b ≤ a*a)) (f : List Int → Bool) (acc : List Int)
    (ok : walk f ys xs.length (sq xs) (fourth xs) acc = true) :
    f (xs.reverse ++ acc) = true := by
  induction sub generalizing acc with
  | slnil => simpa [sq,fourth,walk] using ok
  | @cons u v x h ih =>
    cases u with
    | nil => simpa [sq,fourth,walk] using ok
    | cons a u =>
      exact ih (List.pairwise_cons.mp ord).2 acc
        (walk_step ord (h.cons x) f acc (n := u.length) rfl ok).2
  | @cons₂ u v x h ih =>
    have a := (walk_step ord (h.cons₂ x) f acc (n := u.length) rfl ok).1
    rw [show sq (x::u)-x*x = sq u by simp [sq]; omega,
        show fourth (x::u)-x^4 = fourth u by simp [fourth]; omega] at a
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (List.pairwise_cons.mp ord).2 (x::acc) a

theorem obtain_model {x : List Int} {h k j l : Int}
    (nx : x.Nodup) (lx : x.length=9) (sx : x.sum=h)
    (kx : Even.sq x=k) (jx : ZI.cube x=j) (lx4 : ZI.fourth x=l)
    (px : ∀ z ∈ x, z%2=h%2) (bx : ∀ z ∈ x, z.natAbs ≤ 37)
    (ok : (h,k,j,l) ∈ sparseCases) : ∃ y, (h,k,j,l,y) ∈ sparseList ∧ x.Perm y := by
  let us := (domain h).filter x.contains
  have sub : us.Sublist (domain h) := List.filter_sublist
  have nd : (domain h).Nodup := by unfold domain; split <;> decide +kernel
  have ord : (domain h).Pairwise (fun a b => b*b ≤ a*a) := by
    unfold domain; split <;> decide +kernel
  have n := nd.sublist sub
  have i : us ⊆ x := fun _ t => List.contains_iff_mem.mp (List.mem_filter.mp t).2
  have v : x ⊆ us := fun z t => List.mem_filter.mpr
    ⟨admitPoint h z (px z t) (bx z t),List.contains_iff_mem.mpr t⟩
  have p : x.Perm us.reverse := (Large.perm_of_subset nx v (by
    have := size_subset nx v
    have := size_subset n i
    omega)).trans (List.reverse_perm us).symm
  have e1 : us.reverse.sum = h := (perm_sum p.symm).trans sx
  have e2 : sq us = k := (perm_sum ((p.trans (List.reverse_perm us)).symm.map (fun z => z*z))).trans kx
  have e3 : cube us.reverse = j := (perm_sum (p.symm.map (fun z => z^3))).trans jx
  have e4 : fourth us = l := (perm_sum ((p.trans (List.reverse_perm us)).symm.map (fun z => z^4))).trans lx4
  have e : us.length = 9 := (p.trans (List.reverse_perm us)).symm.length_eq.trans lx
  have r := walk_sound sub ord (included h k j l) [] (by
    rw [e,e2,e4]
    exact List.all_eq_true.mp checked _ ok)
  simp only [List.append_nil,included,e1,e3,bne_self_eq_false,Bool.false_or,
    List.any_eq_true] at r
  obtain ⟨⟨a,b,c,d,y⟩,mem,test⟩ := r
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at test
  rcases test with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,len⟩,suby⟩
  exact ⟨y,mem,p.trans (Large.perm_of_subset (p.nodup_iff.mp nx)
    (fun _ hz => suby _ hz) len.symm)⟩

end Sparse

theorem sparse_complete {x : List Int} {h k j l : Int}
    (nx : x.Nodup) (lx : x.length=9) (sx : x.sum=h)
    (kx : Even.sq x=k) (jx : ZI.cube x=j) (lx4 : ZI.fourth x=l)
    (px : ∀ z ∈ x, z%2=h%2) (bx : ∀ z ∈ x, z.natAbs ≤ 37)
    (ok : (h,k,j,l) ∈ sparseCases) : ∃ y, (h,k,j,l,y) ∈ sparseList ∧ x.Perm y :=
  Sparse.obtain_model nx lx sx kx jx lx4 px bx ok

end Queen75.Unequal
