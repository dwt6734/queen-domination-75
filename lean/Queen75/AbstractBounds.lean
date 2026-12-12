import Queen75.AbstractQuartic

/-!
# Arithmetic restrictions on a 40 by 38 extension

The perimeter and the first moments can also describe a grid with one
reflected line adjoined. The fourth-moment obstruction applies to such a
grid whenever its three repeated column occurrences and its row sum
satisfy the bounds below. Only the first row class needs a coordinate bound.
-/
namespace Queen75.Full
open Queen75.Even
variable {X Y L : Int → List Int} {v t : Int} {r : List Int}

private theorem rescale_F {xs ys ls : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : ZI.Cover xs ys ls ls)
    (lx : xs.length = 40) (ly : ys.length = 38) (ll : ls.length = 38)
    (sx : xs.sum = 0) (sy : ys.sum = v) (sl : ls.sum = v) :
    20*sq ls = 703*sq xs - 740*sq ys + 20*v*v := by
  have cov : ZI.Cover (centred xs 0) (centred ys v) (centred ls v) (centred ls v) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rcases c a ha b hb with hd|hs
    · exact .inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,hs,by omega⟩)
  have len : (centred ls v).length = 38 := by simp [centred,ll]
  have zero : (centred ls v).sum = 0 := by rw [centred_sum,ll,sl]; omega
  have f := ZI.wide_energy (centred_nd nx _) (centred_nd ny _) cov
    (by simp [centred,lx]) (by simp [centred,ly]) len len
    (by rw [centred_sum,lx,sx]; omega) (by rw [centred_sum,ly,sy]; omega)
    zero zero
  rw [sq_centred, sq_centred, sq_centred, lx, ly, ll, sx, sy, sl] at f
  rw [Int.mul_assoc 20 v v]
  omega

theorem AbstractGrid.piece_F (g : AbstractGrid X Y L v) :
    20*(sq (L 0)+sq (L 1)) = 703*(sq (X 0)+sq (X 1)) - 740*(sq (Y 0)+sq (Y 1))+20*v*v := by
  have f := rescale_F (v := v) g.nx g.ny g.total_cover
    (by rw [List.length_append,g.lx 0 (by decide),g.lx 1 (by decide)])
    (by rw [List.length_append,g.ly 0 (by decide),g.ly 1 (by decide)])
    (by rw [List.length_append,g.ll 0 (by decide),g.ll 1 (by decide)])
    (by rw [join_sum,g.sx 0 (by decide),g.sx 1 (by decide),Int.add_zero])
    (by rw [join_sum,g.sy]) (by rw [join_sum,g.sl])
  rwa [join_sq,join_sq,join_sq] at f

/-- The same variance and size bounds as for an actual vacancy grid. -/
theorem AbstractGrid.bounds (g : AbstractGrid X Y L v) (hv : v%2=1)
    (bv : -18 ≤ v ∧ v ≤ 18) (bt : -1 ≤ t ∧ t ≤ 1)
    (lr : r.length = 3) (sr : r.sum = 78*t)
    (nr : 0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300)
    (by0 : ∀ y ∈ Y 0, -37 ≤ y ∧ y ≤ 37)
    (en : sq (X 0)+sq (X 1)+sq (Y 0)+sq (Y 1)+sq (L 0)+sq (L 1) =
      70300+sq r+4*v*v-78*t*t) :
    QuarticData (19*sq (Y 0) - (Y 0).sum*(Y 0).sum)
      ((Y 0).sum - (Y 1).sum) ((L 0).sum - (L 1).sum) v t r := by
  have h0 := g.piece_energy 0 0 (by decide) (by decide)
  have h1 := g.piece_energy 1 0 (by decide) (by decide)
  rw [show ((0:Int)+0)%2 = 0 by decide] at h0
  rw [show ((1:Int)+0)%2 = 1 by decide] at h1
  obtain ⟨hx,hy⟩ := variance_aggregate g.sy g.sl rfl rfl h0 h1 rfl g.variance
  have he := variance_eliminate (u := sq r) (t := t) hx hy g.piece_F
    (by simp only [← Int.add_assoc]; exact en)
  have hq := variance_limit_q (g.ly 0 (by decide)) by0
  have dv := variance_constraints g.sy g.sl bv hv g.variance h0
  obtain ⟨zm,zo,wo,nw,vw,m⟩ := variance_modular (u := sq (Y 0)) g.sy g.sl rfl rfl rfl dv hv bv
  obtain ⟨hz,hw,mod5⟩ := variance_limit_zw hq.1 zm zo bv nr.2 he
  exact ⟨hq,hz,hw,wo,nw,m,mod5,bv,vw,bt,lr,sr,nr,he⟩

theorem AbstractGrid.exclude (g : AbstractGrid X Y L v) (hv : v%2=1)
    (bv : -18 ≤ v ∧ v ≤ 18) (bt : -1 ≤ t ∧ t ≤ 1)
    (lr : r.length = 3) (sr : r.sum = 78*t)
    (nr : 0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300)
    (by0 : ∀ y ∈ Y 0, -37 ≤ y ∧ y ≤ 37)
    (en : sq (X 0)+sq (X 1)+sq (Y 0)+sq (Y 1)+sq (L 0)+sq (L 1) = 70300+sq r+4*v*v-78*t*t) : False := by
  exact g.impossible (g.bounds hv bv bt lr sr nr by0 en)

end Queen75.Full
