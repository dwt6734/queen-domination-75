import Queen75.ThirdRowsCheck

/-!
# Part III. Exact regular rows and the nine common labels

The finite test uses only the outer bound and two certified spacings.
It also includes the one-chain radius 19.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI Queen75.Large RowTest

variable {Z W F L : List Int} {g A : Int}

private theorem options (c : Normalized Z W F L g)
    (pa : 9*g<A) (ra : A≤37) (oa : A%2=1)
    (pw : W.Perm (signedChain (A-g) g)) :
    (A,g) ∈ RowTest.cases := by
  have s := c.steps
  have nd := pw.nodup c.nd
  have v : g=1 → 19 ≤ A := by
    intro h
    subst g
    rcases (show A=11 ∨ A=13 ∨ A=15 ∨ A=17 ∨ 19≤A by omega) with
      rfl|rfl|rfl|rfl|u
    · exact False.elim ((by decide : ¬(signedChain (11-1) 1).Nodup) nd)
    · exact False.elim ((by decide : ¬(signedChain (13-1) 1).Nodup) nd)
    · exact False.elim ((by decide : ¬(signedChain (15-1) 1).Nodup) nd)
    · exact False.elim ((by decide : ¬(signedChain (17-1) 1).Nodup) nd)
    exact u
  have t : g=3 → A%3≠0 := by
    intro h
    subst g
    intro dz
    have k : A=33 := by omega
    subst A
    exact (by decide : ¬(signedChain (33-3) 3).Nodup) nd
  rcases s with rfl|rfl
  · have := v rfl
    rcases (show A=19 ∨ A=21 ∨ A=23 ∨ A=25 ∨ A=27 ∨ A=29 ∨ A=31 ∨ A=33 ∨ A=35 ∨ A=37
      by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have := t rfl
    rcases (show A=29 ∨ A=31 ∨ A=35 ∨ A=37 by omega) with rfl|rfl|rfl|rfl <;> decide

private theorem edge {b t : Int} (c : Normalized Z W F L g) (m : b ∈ W)
    (n : b-t ∈ W) : ∃ v ∈ [t,2*b-t], v ∈ L := by
  rcases c.grid _ m _ n with h|h
  · exact ⟨t,.head _,by rw [show t= -(b-t-b) by omega]; exact c.sl _ h⟩
  · exact ⟨2*b-t,by simp,by rw [show 2*b-t=b-t+b by omega]; exact h⟩

private theorem ends_test (c : Normalized Z W F L g)
    (pw : W.Perm (signedChain (A-g) g)) (hc : check A g=true) :
    ∃ k, RowTest.test A g k=true ∧ k.Perm L := by
  have m : A-g ∈ W := pw.symm.subset (.head _)
  obtain ⟨a,pa,la⟩ := edge (t:=4*g) c m (pw.symm.subset (by simp [signedChain,chain]))
  obtain ⟨b,pb,lb⟩ := edge (t:=8*g) c m (pw.symm.subset (by simp [signedChain,chain]))
  obtain ⟨d,pd,ld⟩ := edge (t:=12*g) c m (pw.symm.subset (by simp [signedChain,chain]))
  obtain ⟨e,pe,le⟩ := edge (t:=16*g) c m (pw.symm.subset (by simp [signedChain,chain]))
  have ka := List.all_eq_true.mp hc _ pa
  have kb := List.all_eq_true.mp ka _ pb
  have kd := List.all_eq_true.mp kb _ pd
  have ke := List.all_eq_true.mp kd _ pe
  have hn : (pack a b d e).Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp ke).1
  have z : 0 ∈ L := by
    apply Classical.byContradiction
    intro missing
    have u := symmetric_even c.nl c.sl missing
    rw [c.labels] at u
    omega
  refine ⟨_,ke,perm_of_subset hn ?_ (by rw [c.labels]; rfl)⟩
  simp [pack,z,la,lb,ld,le,c.sl _ la,c.sl _ lb,c.sl _ ld,c.sl _ le]

private theorem reach_of_mem {x y : Int} {k : List Int} (p : k.Perm L)
    (h : y-x ∈ L ∨ y+x ∈ L) : reach k x y=true := by
  simp only [reach,Bool.or_eq_true,List.contains_iff_mem,p.mem_iff]
  exact h

private theorem row_candidates (c : Normalized Z W F L g)
    (pw : W.Perm (signedChain (A-g) g)) {k : List Int} (p : k.Perm L) :
    F ⊆ candidates A g k := by
  have ws : chain (A-g) g ⊆ W :=
    fun _ hx => pw.symm.subset (List.mem_append.mpr (.inl hx))
  intro y hy
  refine List.mem_filter.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · have m : A+g-2*g ∈ W := by rw [show A+g-2*g=A-g by omega]; exact ws (.head _)
    rcases c.cross (A+g) (.inl m) y hy with h|h
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,p.symm.subset h,by omega⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,p.symm.subset h,by omega⟩))
  · intro t ht
    exact Bool.and_eq_true_iff.mpr ⟨reach_of_mem p (c.cross (t+2*g)
      (.inl (by rw [Int.add_sub_cancel]; exact ws ht)) y hy),
      reach_of_mem p (c.cross (t-2*g) (.inr (by rw [Int.sub_add_cancel]; exact ws ht)) y hy)⟩

theorem Normalized.recover (c : Normalized Z W F L g)
    (pa : 9*g<A) (ra : A≤37) (oa : A%2=1)
    (pw : W.Perm (signedChain (A-g) g)) :
    L.Perm (smallLabels g) ∧ F ⊆ fullRows A g := by
  have hc : check A g=true := List.all_eq_true.mp RowTest.checked _ (options c pa ra oa pw)
  obtain ⟨k,ok,p⟩ := ends_test c pw hc
  have ws : chain (A-g) g ⊆ W :=
    fun _ hx => pw.symm.subset (List.mem_append.mpr (.inl hx))
  have hd : (chain (A-g) g).all (fun x => (chain (A-g) g).all (fun y => reach k x y))=true :=
    List.all_eq_true.mpr (fun _ hx => List.all_eq_true.mpr
      (fun _ hy => reach_of_mem p (c.grid _ (ws hx) _ (ws hy))))
  have sub := row_candidates c pw p
  have l := size_subset c.nf sub
  rw [c.other] at l
  simp only [RowTest.test,hd,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨e,f⟩ := ok.2.resolve_left (by omega)
  exact ⟨by rw [← e]; exact p.symm,fun y hy =>
    List.contains_iff_mem.mp (List.all_eq_true.mp f _ (sub hy))⟩

private theorem chain_subset (A g : Int) : signedChain (A-g) g ⊆ fullRows A g := by
  have a : A-g-4*g=A-5*g := by omega
  have b : A-g-8*g=A-9*g := by omega
  have d : A-g-12*g=A-13*g := by omega
  have e : A-g-16*g=A-17*g := by omega
  simp [signedChain,chain,fullRows,rowPart,a,b,d,e]

variable {qs : List Cell} {i j : Nat} {a z r d s : Int}

theorem Regular.rows_labels (w : Regular qs i j a z r d s) :
    ∃ (u v g A : Int), u%2=1 ∧ v%2=0 ∧ (g=u ∨ g= -u) ∧
      (g=1 ∨ g=3) ∧ 9*g<A ∧ A≤37 ∧ A%2=1 ∧ (X qs i a).Perm (fullChain A g) ∧
      (moved (R qs j) v).Perm (fullRows A g) ∧
      (moved (part4 (D qs i j a) d) (v-u)).Perm (smallLabels g) ∧
      (∀ t : Int, t ∈ moved (part4 (S qs i j a) s) (v+u) ↔ t ∈ smallLabels g) := by
  obtain ⟨rec,_,_,_,_,u,v,g,pu,pv,pg,step,⟨A,l,h,e,pw,px⟩,c,first,second⟩ := w
  obtain ⟨p,sub⟩ := c.recover l h e pw
  refine ⟨u,v,g,A,pu,pv,pg,step,l,h,e,px,?_,p,fun t => (second t).trans p.mem_iff⟩
  have nr : (R qs j).Nodup := shifted_nd _ _ _
  have nd : (moved (R qs j) v).Nodup := by
    rw [moved,List.Nodup,List.pairwise_map]
    exact nr.imp (by intros; omega)
  apply perm_of_subset nd _ (by rw [moved,List.length_map,rec.b.rl]; rfl)
  intro t ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  have := rec.pr
  have := rec.b.rp _ hy
  by_cases k : y%4=r%4
  · exact chain_subset A g (pw.subset ((first _).mp
      (List.mem_map.mpr ⟨y,part4_mem.mpr ⟨hy,k⟩,rfl⟩)))
  exact sub (List.mem_map.mpr ⟨y,part4_mem.mpr ⟨hy,by omega⟩,rfl⟩)

theorem Regular.rows (w : Regular qs i j a z r d s) :
    ∃ v g A : Int, v%2=0 ∧ (g=1 ∨ g=3) ∧ 9*g<A ∧ A≤37 ∧ A%2=1 ∧
      (X qs i a).Perm (fullChain A g) ∧ (moved (R qs j) v).Perm (fullRows A g) := by
  obtain ⟨_,v,g,A,_,p,_,k,m,n,o,x,y,_⟩ := w.rows_labels
  exact ⟨v,g,A,p,k,m,n,o,x,y⟩

end Queen75.Third
