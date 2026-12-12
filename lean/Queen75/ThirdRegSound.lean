import Queen75.ThirdRegCert
import Queen75.ThirdRegLabels
import Queen75.ThirdEvenSound

/-!
# The regular odd-centred case on the board

After the row normalization the two translations differ by an even
offset of absolute value at most forty.  For each offset the shifted
rows and first-colour labels constrain every opposite-parity column.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.Radii
open Queen75.Double (universe55)

variable {qs : List Cell} {i j : Nat} {a q h A v z r d s : Int}

theorem Start.odd_tableau (b : Start qs i j a) (od : OddType qs i j a)
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (px : (X qs i a).Perm (fullChain A 1)) (pq : q%2=0)
    (py : (X qs i a).Perm (h :: (Y qs j).map (·-q))) :
    Tableau qs i j a q h A 55 := by
  obtain ⟨lo,core',frame⟩ := b.odd_labels_frame od ba px pq py
  have o := od.1
  have atx (x : Int) (hx : x ∈ fullChain A 1) : -37 ≤ x+a ∧ x+a ≤ 37 := by
    have := shifted_range (px.symm.subset hx)
    omega
  have aty (y : Int) (hy : y ∈ fullChain A 1) (ne : y ≠ h) :
      -37 ≤ y+q+j ∧ y+q+j ≤ 37 := by
    have hy' := (List.mem_cons.mp (py.subset (px.symm.subset hy))).resolve_left ne
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy'
    have := shifted_range ht
    omega
  have x1 := atx A ((Reg.mem_chain ba).mpr (by omega))
  have x2 := atx (-A) ((Reg.mem_chain ba).mpr (by omega))
  have y1 := aty A ((Reg.mem_chain ba).mpr (by omega))
  have y2 := aty (-A) ((Reg.mem_chain ba).mpr (by omega))
  have y3 := aty (A-2) ((Reg.mem_chain ba).mpr (by omega))
  have y4 := aty (2-A) ((Reg.mem_chain ba).mpr (by omega))
  refine ⟨b,by omega,by omega,by omega,by omega,by omega,py,?_,core',b.ax.ndD _,?_,?_⟩
  · have sub : X qs i a ⊆ signs (radii A.toNat) := by
      intro x hx
      have := (Reg.mem_chain ba).mp (px.subset hx)
      exact Nineteen.signs_abs.mpr (List.mem_map.mpr
        ⟨(x.natAbs-(A.toNat-18))/2,List.mem_range.mpr (by omega),by omega⟩)
    obtain ⟨rest,p⟩ := Even.extraction _ _ b.ax.nd sub
    have l := p.length_eq
    change (signs (radii A.toNat)).length = (X qs i a ++ rest).length at l
    rw [List.length_append,show (X qs i a).length=20 from b.ax.size] at l
    simp only [radii,signs,List.length_append,List.length_map,List.length_range] at l
    rw [List.eq_nil_of_length_eq_zero (show rest.length=0 by omega),List.append_nil] at p
    exact p.symm
  · rw [shift_H,List.length_map,b.hl]
  · intro l hl
    refine ⟨?_,frame l hl⟩
    rw [shift_H] at hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    have := hp _ hu
    omega

private theorem shifted (pr : (moved (R qs j) v).Perm (fullRows A 1)) (q : Int) :
    (Rb qs j q).Perm ((fullRows A 1).map (·+(v-q))) := by
  have pp := pr.map (·+(v-q))
  rw [moved,List.map_map] at pp
  rw [Rb,shift_rows]
  have e : (fun x : Int => x-q) = (fun x : Int => x+(v-q)) ∘ (·-v) := by
    funext x
    simp only [Function.comp_apply]
    omega
  rw [e]
  exact pp

private theorem Tableau.fit (g : Tableau qs i j a q h A 55)
    {t y : Int} (ht : t ∈ T qs i a) (hy : y ∈ Rb qs j q) :
    admits A.toNat 0 t.natAbs y = true := by
  have hit : y-t ∈ Hb qs i j a q ∨ y+t ∈ Hb qs i j a q := by
    rw [shift_H]
    rw [Rb,shift_rows] at hy
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
    rcases g.b.tr t ht l hl with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,h,by omega⟩)
  have ok (l : Int) (hl : l ∈ Hb qs i j a q) :
      l.natAbs ≤ 18 ∨ l.natAbs = 2*A.toNat-18 := by
    have := g.radius
    have f := (g.hb.2.2.2 _ hl).2
    unfold InFrame at f
    omega
  simp only [admits,beq_self_eq_true,Bool.true_or,Bool.true_and,
    Bool.or_eq_true,decide_eq_true_eq]
  rcases show (t.natAbs:Int)=t ∨ (t.natAbs:Int) = -t by omega with e|e
  · rw [e]
    exact hit.imp (ok _) (ok _)
  · rw [e,show y - -t = y+t by omega,show y + -t = y-t by omega]
    exact hit.symm.imp (ok _) (ok _)

theorem Regular.checked (w : Regular qs i j a z r d s)
    (g : Tableau qs i j a q h A 55) (pv : v%2=0) (pq : q%2=0)
    (pr : (moved (R qs j) v).Perm (fullRows A 1))
    (ck : Reg.Checked A.toNat) : False := by
  obtain ⟨c,ok,hc⟩ := ck
  have ba := g.radius
  have pp := shifted pr q
  have y1 : A-1+(v-q) ∈ Rb qs j q := pp.symm.subset
    (List.mem_map.mpr ⟨_,show A-1 ∈ fullRows A 1 from List.mem_cons_self,rfl⟩)
  have y2 : -(A-1)+(v-q) ∈ Rb qs j q := pp.symm.subset
    (List.mem_map.mpr ⟨_,show -(A-1) ∈ fullRows A 1 from
      List.mem_append.mpr (.inr (List.mem_map_of_mem List.mem_cons_self)),rfl⟩)
  have := shifted_range y1
  have := shifted_range y2
  have := g.q_bound
  have off : -40 ≤ v-q ∧ v-q ≤ 40 := by omega
  obtain ⟨n,hn,en⟩ : ∃ n ∈ List.range 41, 2*(n:Int)-40=v-q :=
    ⟨((v-q+40)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  have h0 := List.all_eq_true.mp hc _ hn
  dsimp only at h0
  rw [en,show (A.toNat:Int)=A by omega] at h0
  let rs := (fullRows A 1).map (·+(v-q))
  have sub : T qs i a ⊆ Reg.vacancy A.toNat rs := by
    intro t ht
    have := shifted_range ht
    have := g.a_bound
    have := g.b.tp t ht
    have := w.1.o.1
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(t+55).toNat,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨by omega,by omega⟩,fun y hy => g.fit ht (pp.symm.subset hy)⟩
  have l := size_subset (show (T qs i a).Nodup from shifted_nd _ _ _) sub
  unfold rs at l
  have lt := g.b.tl
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at h0
  obtain ⟨tx,ry⟩ := h0.resolve_left (by omega)
  simp only [Reg.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨ht,miss⟩,hz⟩,gain⟩,xy⟩ := ok
  exact c.excludes_general g ht miss hz gain xy
    (fun _ m => tx _ (sub m)) (fun _ m => ry _ (pp.subset m))

theorem Regular.by_checks (w : Regular qs i j a z r d s)
    (checks : ∀ n ∈ [21,23,25,27,29,31,33,35,37], Reg.Checked n) : False := by
  obtain ⟨v,A,pv,lo,hi,po,px,pr⟩ := w.unit
  obtain ⟨q,h,pq,py⟩ := Reg.rows w.1.b ⟨lo,hi,po⟩ px
  have g := w.1.b.odd_tableau w.1.o ⟨lo,hi,po⟩ px pq py
  have m : A.toNat ∈ [21,23,25,27,29,31,33,35,37] := by
    have := g.radius
    simp
    omega
  exact w.checked g pv pq pr (checks _ m)

end Queen75.Third
