import Queen75.ThirdOpenCert
import Queen75.ThirdRegSound

/-!
# Unit-step odd columns with arbitrary complementary rows

The regular chain argument can be extended to the other split without
a row reconstruction.  At the two extrema of the complementary columns,
the signed candidate rows lie in a common bounded list.  Its construction
includes a central row at most once.
-/
namespace Queen75.Third.OpenBand
open Queen75.BoardReflection Queen75.Imbalance Queen75.Radii
open Queen75.Double (universe55)
variable {qs : List Cell} {i j : Nat} {a q h A : Int}

private theorem mem_evens {x n : Nat} (p : x%2=0) (b : x ≤ n) : x ∈ evens n :=
  List.mem_map.mpr ⟨x/2,List.mem_range.mpr (by omega),by omega⟩

private theorem ends {ts : List Int} (l : 17 ≤ ts.length) :
    ∃ x ∈ ts, ∃ y ∈ ts, ∀ t ∈ ts, x.natAbs ≤ t.natAbs ∧ t.natAbs ≤ y.natAbs := by
  letI : Std.Antisymm (fun x y : Nat => x ≤ y) := ⟨by intros; omega⟩
  have ne : ts.map Int.natAbs ≠ [] := by
    intro e
    have m := congrArg List.length e
    rw [List.length_map,List.length_nil] at m
    omega
  cases a : (ts.map Int.natAbs).min? with
  | none => exact (ne (List.min?_eq_none_iff.mp a)).elim
  | some m =>
    obtain ⟨hm,lo⟩ := (List.min?_eq_some_iff Nat.le_refl (by intros; omega)
      (fun _ _ _ => Nat.le_min)).mp a
    cases b : (ts.map Int.natAbs).max? with
    | none => exact (ne (List.max?_eq_none_iff.mp b)).elim
    | some M =>
      obtain ⟨hM,hi⟩ := (List.max?_eq_some_iff Nat.le_refl (by intros; omega)
        (fun _ _ _ => Nat.max_le)).mp b
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hM
      exact ⟨x,hx,y,hy,fun _ ht =>
        ⟨lo _ (List.mem_map_of_mem ht),hi _ (List.mem_map_of_mem ht)⟩⟩

private theorem width {ts : List Int} {m M : Nat} (pm : m%2=0) (nd : ts.Nodup) (l : 17 ≤ ts.length)
    (b : ∀ t ∈ ts, t%2=0 ∧ m ≤ t.natAbs ∧ t.natAbs ≤ M) : m + 16 ≤ M := by
  let us := (List.range 8).map (fun k : Nat => m+2*k)
  apply Classical.byContradiction
  intro h
  have sub : ts ⊆ signs us := by
    intro t ht
    obtain ⟨p,lo,hi⟩ := b t ht
    exact Nineteen.signs_abs.mpr (List.mem_map.mpr
        ⟨(t.natAbs-m)/2,List.mem_range.mpr (by omega),by omega⟩)
  have := size_subset nd sub
  simp only [signs,us,List.length_map,List.length_append,List.length_range] at this
  omega

private theorem hole (d : Tableau qs i j a q h A 55) :
    ∃ e ∈ alternatives A.toNat, e ∉ Hb qs i j a q := by
  apply Classical.byContradiction
  intro no
  have s : alternatives A.toNat ++ core ⊆ Hb qs i j a q := by
    intro x hx
    rcases List.mem_append.mp hx with ha|hc
    · exact Classical.byContradiction fun hn => no ⟨x,ha,hn⟩
    · exact d.hb.1 hc
  have nd : (alternatives A.toNat ++ core).Nodup := by
    have := d.radius
    simp [alternatives,core,signs] <;> omega
  have b := size_subset nd s
  rw [d.hb.2.2.1] at b
  exact (show ¬(20 ≤ 19) by decide) b

private theorem admits_at (d : Tableau qs i j a q h A 55) {e : Int}
    (he : e=0 ∨ e ∉ Hb qs i j a q) {t r : Int}
    (ht : t ∈ T qs i a) (hr : r ∈ Rb qs j q) :
    admits A.toNat e t.natAbs r = true := by
  have hit : r-t ∈ Hb qs i j a q ∨ r+t ∈ Hb qs i j a q := by
    rw [shift_H]
    rw [Rb,shift_rows] at hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    rcases d.b.tr t ht y hy with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,h,by omega⟩)
  have ok (l : Int) (hl : l ∈ Hb qs i j a q) :
      (e = 0 ∨ l ≠ e) ∧ (l.natAbs ≤ 18 ∨ l.natAbs = 2*A.toNat-18) := by
    have f := (d.hb.2.2.2 _ hl).2
    have := d.radius
    unfold InFrame at f
    exact ⟨he.imp_right (fun n eq => n (eq ▸ hl)),by omega⟩
  simp only [admits,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
  rcases show (t.natAbs:Int)=t ∨ (t.natAbs:Int) = -t by omega with e'|e'
  · rw [e']
    exact hit.imp (ok _) (ok _)
  · rw [e',show r - -t = r+t by omega,show r + -t = r-t by omega]
    exact hit.symm.imp (ok _) (ok _)

private theorem choose {cs : List Trial} {ts rs : List Int}
    (d : Tableau qs i j a q h A 55) (sub : T qs i a ⊆ ts) (sr : Rb qs j q ⊆ rs)
    (ok : works cs ts rs = true) :
    ∃ c ∈ cs, T qs i a ⊆ c.xs ∧ Rb qs j q ⊆ c.ys := by
  have len := size_subset (show (Rb qs j q).Nodup from shifted_nd _ _ _) sr
  rw [d.r_len] at len
  simp only [works,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨c,hc,tx,ry⟩ := ok.resolve_left (by omega)
  exact ⟨c,hc,fun _ h => tx _ (sub h),fun _ h => ry _ (sr h)⟩

private theorem trial (d : Tableau qs i j a q h A 55) (o : OddType qs i j a)
    (ck : Checked A.toNat) :
    ∃ c : Trial, Reg.check c A.toNat = true ∧ T qs i a ⊆ c.xs ∧ Rb qs j q ⊆ c.ys := by
  obtain ⟨cs,good,cover⟩ := ck
  have lt : 17 ≤ (T qs i a).length := by have := d.b.tl; omega
  obtain ⟨x,hx,y,hy,bd⟩ := ends lt
  have r := d.radius
  have op := o.1
  have ev (t : Int) (ht : t ∈ T qs i a) : t%2=0 ∧ t.natAbs ≤ 74-A.toNat := by
    have := shifted_range ht
    have := d.b.tp _ ht
    have := d.a_bound
    omega
  have px := ev x hx
  have py := ev y hy
  have lo := (bd x hx).2
  have mm : x.natAbs ∈ evens y.natAbs := mem_evens (by omega) lo
  have big : y.natAbs ∈ evens (74-A.toNat) := mem_evens (by omega) (by omega)
  have wd : x.natAbs + 16 ≤ y.natAbs :=
    width (by omega) (shifted_nd _ _ _) lt (fun t ht => ⟨(ev _ ht).1,bd t ht⟩)
  have st : T qs i a ⊆ axisT x.natAbs y.natAbs := by
    intro t ht
    have := ev t ht
    exact Nineteen.signs_abs.mpr (List.mem_filter.mpr
      ⟨mem_evens (by omega) (bd t ht).2,decide_eq_true (bd t ht).1⟩)
  have sr (e : Int) (he : e=0 ∨ e ∉ Hb qs i j a q) :
      Rb qs j q ⊆ axisR A.toNat x.natAbs y.natAbs e := by
    intro u hu
    have := d.parity _ hu
    have := shifted_range hu
    have := d.q_bound
    refine List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨(u+55).toNat,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨by omega,by omega⟩,admits_at d he hx hu⟩,admits_at d he hy hu⟩
  have h0 := List.all_eq_true.mp (List.all_eq_true.mp cover _ big) _ mm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h0
  rcases h0 with (bad|ok)|alts
  · omega
  · obtain ⟨c,hc,sub⟩ := choose d st (sr 0 (.inl rfl)) ok
    exact ⟨c,good _ hc,sub⟩
  · obtain ⟨e,he,ne⟩ := hole d
    obtain ⟨c,hc,sub⟩ := choose d st (sr e (.inr ne)) (List.all_eq_true.mp alts _ he)
    exact ⟨c,good _ hc,sub⟩

theorem reject (b : Start qs i j a) (o : OddType qs i j a)
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (px : (X qs i a).Perm (fullChain A 1))
    (checks : ∀ n ∈ [21,23,25,27,29,31,33,35,37], Checked n) : False := by
  obtain ⟨q,h,pq,py⟩ := Reg.rows b ba px
  have g := b.odd_tableau o ba px pq py
  have m : A.toNat ∈ [21,23,25,27,29,31,33,35,37] := by
    have := g.radius
    simp
    omega
  obtain ⟨c,ok,st,sr⟩ := trial g o (checks _ m)
  simp only [Reg.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨ht,miss⟩,hz⟩,gain⟩,xy⟩ := ok
  exact c.excludes_general g ht miss hz gain xy st sr

end Queen75.Third.OpenBand
