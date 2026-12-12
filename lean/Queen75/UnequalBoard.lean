import Queen75.UnequalCentred
import Queen75.FourthLabels

/-!
# Transport of the unequal split between board and half-scale coordinates

A negative sign on the first coordinate interchanges the difference
and sum lists. It does not require a parity-changing board operation.
-/
namespace Queen75.Unequal
open Queen75.ZI Queen75.Large Queen75.Four Queen75.Spacing
set_option maxHeartbeats 4000000

private theorem refl_cover {r u d s : List Int} (c : Cover r u d s) :
    Cover (r.map Neg.neg) u s d := by
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  rcases c _ hz _ hy with hd|hs
  · right; rwa [show y + -z = y-z by omega]
  · left; rwa [show y - -z = y+z by omega]

private theorem refl_nd {r : List Int} (n : r.Nodup) : (r.map Neg.neg).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact n.imp (by intro i j h; change -i ≠ -j; omega)

private theorem refl_width {r x : List Int} (h : width (r++x)) :
    width (r.map Neg.neg ++ x.map Neg.neg) := by
  rw [← List.map_append]
  intro a ha b hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  have := h _ hs _ ht
  omega

private theorem vacancy_width (ts : List Nat) (i a : Nat) :
    width (axis (piece (linesOf ts i) a) ++ axis (piece (linesOf ts i) (a+2))) := by
  have h {b : Nat} {z : Int} (hz : z ∈ axis (piece (linesOf ts i) b)) :
      0 ≤ z ∧ z ≤ 74 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hx := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    have := (vacant_mem.mp hx).1
    omega
  intro x hx y hy
  rcases List.mem_append.mp hx with hx|hx <;>
    rcases List.mem_append.mp hy with hy|hy <;>
      have := h hx <;> have := h hy <;> omega

variable {qs : List Cell} {i j a b : Nat}

def branch (qs : List Cell) (i j a b : Nat) : Prop :=
  Raw (R qs i a) (U qs j b) (X qs i a) (Y qs j b)
    (D qs a b) (S qs a b) (F qs a b) (G qs a b) a b ∨
  Raw ((R qs i a).map Neg.neg) (U qs j b) ((X qs i a).map Neg.neg) (Y qs j b)
    (S qs a b) (D qs a b) (G qs a b) (F qs a b) (-(a:Int)) b
theorem on_board (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (lab : Unequal qs a b) : branch qs i j a b := by
  obtain ⟨l,k,t,v⟩ := sp.ten_nine sel
  have nr : (R qs i a).Nodup := R_nd ..
  have nu : (U qs j b).Nodup := U_nd ..
  have nx : (X qs i a).Nodup := R_nd ..
  have ny : (Y qs j b).Nodup := U_nd ..
  have lr : (R qs i a).length=10 := by simpa [R,axis] using l
  have lu : (U qs j b).length=10 := by simpa [U,axis] using k
  have lx : (X qs i a).length=9 := by simpa [X,R,axis] using t
  have ly : (Y qs j b).length=9 := by simpa [Y,U,axis] using v
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    (colour_sizes sel).2 (by rw [sel.matching]; decide) sel.covered
  have fl : (D qs a b).length+(F qs a b).length=19 := fb.differences
  have gl : (S qs a b).length+(G qs a b).length=19 := fb.sums
  have big : Cover (R qs i a) (U qs j b) (D qs a b) (S qs a b) := axis_cover sp.covered
  obtain ⟨ed,es,ef,eg⟩ := opposite_labels (colour qs 1) a b
  have small : Cover (X qs i a) (Y qs j b) (D qs a b) (S qs a b) := by
    have h := axis_cover (piece_cover sel.covered (a+2) (b+2))
    rw [ed,es] at h
    exact h
  have ry : Cover (R qs i a) (Y qs j b) (F qs a b) (G qs a b) :=
    axis_cover (piece_cover sel.covered a (b+2))
  have xu : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
    have h := axis_cover (piece_cover sel.covered (a+2) b)
    rw [ef,eg] at h
    exact h
  have wr : width (R qs i a ++ X qs i a) := vacancy_width (qs.map Prod.fst) i a 
  have wu : width (U qs j b ++ Y qs j b) := vacancy_width (qs.map Prod.snd) j b
  have dc : congr (D qs a b) ((b:Int)-a) :=
    fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
  have sc : congr (S qs a b) ((b:Int)+a) :=
    fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
  have fc : congr (F qs a b) ((b:Int)+2-a) :=
    fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
  have gc : congr (G qs a b) ((b:Int)+2+a) :=
    fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2
  change ((D qs a b).length=9 ∧ (S qs a b).length=11) ∨
    ((D qs a b).length=11 ∧ (S qs a b).length=9) at lab
  rcases lab with ⟨l₁,l₂⟩|⟨l₁,l₂⟩
  · exact .inl ⟨⟨nr,ny,lr,ly,by omega,by omega,ry⟩,
      ⟨nu,nx,lu,lx,by rw [List.length_map]; omega,by omega,Large.transpose xu⟩,
      big,small,l₁,l₂,fun _ h => residue h,fun _ h => residue h,
      fun _ h => residue h,fun _ h => residue h,dc,sc,fc,gc,wr,wu⟩
  · refine .inr ⟨⟨refl_nd nr,ny,by rw [List.length_map,lr],ly,by omega,by omega,refl_cover ry⟩,
      ⟨nu,refl_nd nx,lu,by rw [List.length_map,lx],by rw [List.length_map]; omega,
        by omega,Large.transpose (refl_cover xu)⟩,refl_cover big,refl_cover small,l₂,l₁,
      ?_,fun _ h => residue h,?_,fun _ h => residue h,?_,?_,?_,?_,refl_width wr,wu⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      have := residue hz
      omega
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      have := residue hz
      omega
    · intro x hx; have := sc _ hx; omega
    · intro x hx; have := dc _ hx; omega
    · intro x hx; have := gc _ hx; omega
    · intro x hx; have := fc _ hx; omega
end Queen75.Unequal
