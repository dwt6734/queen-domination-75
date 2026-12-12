import Queen75.FourthPatterns
import Queen75.FourthJoint

/-!
# The two equal-count branches with 27 remaining ordered shapes

The mixed rectangle in the ten-label branch is used only in its full
orientation. In the nine-label branch, both mixed rectangles are used,
with independent omissions from the common second axis.
-/
namespace Queen75.Large
open Queen75.Four Queen75.ZI Queen75.Imbalance
open Queen75.Radii (signs)
open Paired

theorem Paired.Joint.remaining_cases {w v l f g : List Int} (h : Joint w v l)
    (mixed : Mixed w v f g) (budget : f.length+g.length ≤ 20) :
    ∃ ws vs ks, (ws,vs,ks) ∈ remaining ∧ w.Perm (signs ws) ∧ v.Perm (signs vs) ∧
      l.Perm (0 :: signs ks) := by
  obtain ⟨ws,vs,ks,m,pw,pv,pl⟩ := h.cases
  exact ⟨ws,vs,ks,Paired.filter budget (mixed.perm pw pv) m,pw,pv,pl⟩

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.mixed (sel : SelectedGrid qs i j) (h : Nine qs i j a b p q)
    {v : List Int} (mx : Missing (sub (X qs i a) p) v) (my : Missing (sub (Y qs j b) q) v) :
    Mixed (sub (R qs i a) p) v (sub (F qs a b) (q-p)) (sub (G qs a b) (q+p)) := by
  obtain ⟨m,pm⟩ := mx
  obtain ⟨n,pn⟩ := my
  refine .inr ⟨m,pm.symm.subset List.mem_cons_self,n,pn.symm.subset List.mem_cons_self,?_,?_⟩
  · have ty := pn.erase n
    simp only [List.erase_cons_head] at ty
    exact fun x hx y hy => mixed_cover sel a b p q x hx y (ty.subset hy)
  · have tx := pm.erase m
    simp only [List.erase_cons_head] at tx
    have c : Cover (X qs i a) (U qs j b) (F qs a b) (G qs a b) := by
      have hh := axis_cover (piece_cover sel.covered (a+2) b)
      obtain ⟨_,_,e₁,e₂⟩ := opposite_labels (Spacing.colour qs 1) a b
      rw [e₁,e₂] at hh
      exact hh
    exact fun x hx y hy => translate_cover c p q x (tx.subset hx) y (h.agree.subset hy)

theorem Ten.mixed (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    Mixed (sub (R qs i a) p) (sub (U qs j b) q)
      (sub (D qs a b) (q-p)) (sub (S qs a b) (q+p)) ∧
    (sub (D qs a b) (q-p)).length + (sub (S qs a b) (q+p)).length ≤ 20 := by
  refine ⟨.inl (translate_cover (axis_cover sp.covered) p q),?_⟩
  have fb := four_bounds sp.ax sp.by' (k:=1) (by rw [sel.opposite])
    (colour_sizes sel).2 (by rw [sel.matching]; decide) sel.covered
  have dl : (D qs a b).length + (F qs a b).length = 19 := fb.differences
  have sl : (S qs a b).length + (G qs a b).length = 19 := fb.sums
  have := h.data.dSize
  have := h.data.sSize
  simp only [sub,List.length_map]
  omega

theorem Ten.remaining (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) :
    ∃ ws vs ks, (ws,vs,ks) ∈ Paired.remaining ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs vs) ∧
      (sub (F qs a b) (q-p)).Perm (0 :: signs ks) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs ws) := by
  obtain ⟨m,bud⟩ := h.mixed sel sp
  obtain ⟨ws,vs,ks,t,r,u,l⟩ := h.joint.remaining_cases m bud
  obtain ⟨x,px⟩ := h.complete.xMiss
  obtain ⟨y,py⟩ := h.complete.yMiss
  exact ⟨ws,vs,ks,t,r,u,l,⟨x,u.symm.trans px⟩,⟨y,r.symm.trans py⟩⟩

theorem Nine.remaining (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) :
    ∃ ws vs ks, (ws,vs,ks) ∈ Paired.remaining ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs ws) ∧
      (sub (D qs a b) (q-p)).Perm (0 :: signs ks) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs vs) := by
  obtain ⟨v,t,mx,my⟩ := h.joint sel sp
  obtain ⟨lf,lg⟩ := h.mixed_size sel sp
  obtain ⟨ws,vs,ks,row,r,u,l⟩ := t.remaining_cases (h.mixed sel mx my) (by omega)
  obtain ⟨x,px⟩ := mx
  obtain ⟨y,py⟩ := my
  exact ⟨ws,vs,ks,row,r,h.agree.symm.trans r,l,⟨x,u.symm.trans px⟩,⟨y,u.symm.trans py⟩⟩

end Queen75.Large
