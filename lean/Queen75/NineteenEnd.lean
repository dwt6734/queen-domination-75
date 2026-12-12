import Queen75.Frontier
import Queen75.NineteenCases
import Queen75.NineteenCheck
import Queen75.NineteenTails
import Queen75.NineteenDiameter
import Queen75.ColourBalance

/-!
# No 39 by 38 vacancy grid

The reduction and verification do not enumerate placements. They use
the common labels in both directions, the diameter of the board and
the energy required by the column and row repetitions.
-/
namespace Queen75
namespace Nineteen
open Queen75.Radii

private theorem restrict {qs : List Cell} {i j : Nat} {a : Int}
    (b : Board qs i j a) {zs us : List Nat} (pz : (Z qs i a).Perm (signs zs))
    (sub : T qs i a ⊆ signs us) : T qs i a ⊆ signs (clipped zs us) := by
  intro t ht
  refine signs_abs.mpr (List.mem_filter.mpr ⟨signs_abs.mp (sub ht),List.all_eq_true.mpr ?_⟩)
  intro z hz
  have bd := b.diameter z (pz.symm.subset (mem_signs.mpr ⟨z,hz,.inl rfl⟩)) t ht
  exact decide_eq_true (by omega)

theorem Board.impossible {qs : List Cell} {i j : Nat} {a : Int}
    (b : Board qs i j a) : False := by
  obtain ⟨zs,ks,rs,us,hm,pz,pk,pr,sub⟩ := b.grid.cases
  have subset := restrict b pz sub
  rw [← attached] at hm
  obtain ⟨⟨item,c⟩,hmem,hitem⟩ := List.mem_map.mp hm
  change item = (zs,ks,rs,us) at hitem
  subst item
  have cert := List.all_eq_true.mp certified _ hmem
  exact b.grid.rejectH pz pr (finish := finish zs ks rs (clipped zs us)) (cert := c)
    (fun _ hn hs e => Bool.false_ne_true
      ((b.grid.finish_false pz pk pr subset hs hn b.lower).symm.trans e)) cert

theorem no_row39 {qs : List Cell} (h : Full.Row39 qs) : False := by
  obtain ⟨i,j,a,b⟩ := setup h
  exact b.impossible

end Nineteen

theorem no_39_by_38 {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38)
    (nx : nCols qs = 39) (ny : nRows qs = 38) : False := by
  have b := balanced38 ok dom hk
  have hx : (Full.cols qs).length = 39 := by
    simp only [Full.cols,Full.axis,List.length_map,← total_cols,nx]
  have hy : (Full.rows qs).length = 38 := by
    simp only [Full.rows,Full.axis,List.length_map,← total_rows,ny]
  have exists20 : has20y qs := by
    have n := (direction ok dom hk b).notLift
    obtain ⟨_,_,_,u,_,v,_,w,_,y,_⟩ := b
    have z := n (by unfold has20x; unfold nCols at nx; omega) (.inr nx)
    unfold has20y
    unfold nRows at ny
    omega
  rcases exists20 with h|h
  · exact Nineteen.no_row39 (Full.setup39 ok dom b hk hx hy 0 h)
  · exact Nineteen.no_row39 (Full.setup39 ok dom b hk hx hy 1 h)

end Queen75
