import Queen75.Eq19UModels
import Queen75.UnequalAP
import Queen75.UnequalSparse

namespace Queen75.Unequal
open Queen75.Even Queen75.ZI
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private def lower (y : List Int) := (y.map Int.natAbs).min?.getD 0

private def valid (h k j l : Int) (y : List Int) : Bool :=
  (sparseCases.contains (h,k,j,l) &&
    sparseList.all (fun t =>
      (t.1,t.2.1,t.2.2.1,t.2.2.2.1) != (h,k,j,l) || t.2.2.2.2 == y)) ||
  (decide (1 ≤ lower y) && decide y.Nodup && y.length == 9 &&
    h%2 == (lower y:Int)%2 && y.sum == h && sq y == k && fourth y == l &&
    y.all (fun x => x%2 == (lower y:Int)%2) &&
    y.all (ap (lower y)).contains && (inner (lower y)).all y.contains)

private theorem all_valid :
    minorModels.all (fun t => valid t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by
  decide +kernel

/-- Both the sparse moment tests and the quartic proof apply to unordered axes.
For the inconsistent entry in the table, the sparse test has no solution. -/
theorem model_complete {x y : List Int} {h k j l : Int}
    (nx : x.Nodup) (lx : x.length=9) (sx : x.sum=h)
    (kx : Even.sq x=k) (jx : ZI.cube x=j) (lx4 : ZI.fourth x=l)
    (px : ∀ z ∈ x, z%2=h%2) (bx : ∀ z ∈ x, z.natAbs ≤ 37)
    (ok : (h,k,j,l,y) ∈ minorModels) : x.Perm y := by
  have v : valid h k j l y = true := List.all_eq_true.mp all_valid _ ok
  unfold valid at v
  rcases Bool.or_eq_true_iff.mp v with a|b
  · obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨z,hz,p⟩ := sparse_complete nx lx sx kx jx lx4 px bx (List.contains_iff_mem.mp m)
    have e := List.all_eq_true.mp n _ hz
    simp only [bne_self_eq_false,Bool.false_or,beq_iff_eq] at e
    rwa [← e]
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
      List.all_eq_true,List.contains_iff_mem] at b
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,ny⟩,ly⟩,par⟩,sy⟩,ky⟩,fy⟩,py⟩,sub⟩,inc⟩ := b
    exact ap_unique pos nx ny lx ly (fun z hz => (px z hz).trans par) py
      (sx.trans sy.symm) (kx.trans ky.symm) (lx4.trans fy.symm)
      (fun _ hz => sub _ hz) (fun _ hz => inc _ hz)

end Queen75.Unequal
