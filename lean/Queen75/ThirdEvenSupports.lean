import Queen75.ThirdEvenCert

/-!
# The odd vacancy axes in the even-centred case

Choose the minimum and maximum absolute column. Every vacant row must
be reached at each extreme. The core uses seventeen of the nineteen
distinct labels, so at least one of the three alternative labels is
missing. This gives a refined test when the broad support is too large.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.Radii

def Rb (qs : List Cell) (j : Nat) (q : Int) := coords (rows qs (1-j)) (j+q)
def Hb (qs : List Cell) (i j : Nat) (a q : Int) := diff (groupAt qs i j) a (j+q)
def Db (qs : List Cell) (i j : Nat) (a q : Int) := diff (groupAt qs i (1-j)) a (j+q)
def Sb (qs : List Cell) (i j : Nat) (a q : Int) := plus (groupAt qs i (1-j)) a (j+q)

variable {qs : List Cell} {i j : Nat} {a q h A : Int}

theorem shift_H (qs : List Cell) (i j : Nat) (a q : Int) :
    Hb qs i j a q = (H qs i j a).map (·-q) := by
  simp only [Hb,H,diff,Spacing.D,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
  apply List.map_congr_left
  intro x hx
  omega

theorem shift_rows (ts : List Nat) (j : Nat) (q : Int) :
    coords ts (j+q) = (coords ts j).map (·-q) := by
  simp only [coords,List.map_map,Function.comp_def,Spacing.shift]
  apply List.map_congr_left
  intro x hx
  unfold Spacing.shift
  omega

theorem Band.square (d : Band qs i j a q h A) :
    (X qs i a).Perm (signs (radii A.toNat)) := by
  have := d.radius
  have e : band A = signs (radii A.toNat) := by
    unfold band signs radii
    simp only [List.map_map,Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro x hx <;> (try simp only [Int.ofNat_eq_coe]) <;> omega
  rw [← e]
  exact d.px

theorem Band.hb (d : Band qs i j a q h A) :
    core ⊆ Hb qs i j a q ∧ (Hb qs i j a q).Nodup ∧ (Hb qs i j a q).length=19 ∧
      ∀ z ∈ Hb qs i j a q, z%2=0 ∧ InFrame A z := by
  rw [shift_H]
  exact ⟨d.short,d.completed.nh,d.completed.lh,fun z hz => ⟨d.completed.ph z hz,d.frame z hz⟩⟩

theorem Band.oddR (d : Band qs i j a q h A) (r : Int) (hr : r ∈ Rb qs j q) :
    r%2=1 ∧ r.natAbs ≤ 76-A.toNat := by
  have := d.q_bound
  have := d.radius
  have := d.p
  have := d.b.rj
  have := shifted_range hr
  omega

theorem Band.r_len (d : Band qs i j a q h A) : (Rb qs j q).length = 18 := by
  rw [Rb,coords,List.length_map]
  exact d.b.r18

theorem Band.oddT (d : Band qs i j a q h A) (t : Int) (ht : t ∈ T qs i a) :
    t%2=1 ∧ t.natAbs ≤ 74-A.toNat := by
  have := d.b.tp t ht
  have := d.ev.1
  have := d.a_bound
  have := d.radius
  have := shifted_range ht
  omega

private theorem mem_odds {x n : Nat} (p : x%2 = 1) (b : x ≤ n) : x ∈ odds n :=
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

private theorem width {ts : List Int} {m M : Nat} (pm : m%2=1) (nd : ts.Nodup) (l : 17 ≤ ts.length)
    (b : ∀ t ∈ ts, t%2=1 ∧ m ≤ t.natAbs ∧ t.natAbs ≤ M) : m + 16 ≤ M := by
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

theorem Band.range (d : Band qs i j a q h A) : A.toNat ∈ [28,30,32,34,36] := by
  have := d.radius
  simp
  omega

private theorem Band.hole (d : Band qs i j a q h A) :
    ∃ e ∈ alternatives A.toNat, e ∉ Hb qs i j a q := by
  apply Classical.byContradiction
  intro no
  have s : alternatives A.toNat ++ core ⊆ Hb qs i j a q := by
    intro x hx
    rcases List.mem_append.mp hx with ha|hc
    · exact Classical.byContradiction fun hn => no ⟨x,ha,hn⟩
    · exact d.hb.1 hc
  have nd : (alternatives A.toNat ++ core).Nodup := by
    rcases (show A.toNat=28 ∨ A.toNat=30 ∨ A.toNat=32 ∨ A.toNat=34 ∨ A.toNat=36 by
      have := d.radius; omega) with e|e|e|e|e <;> rw [e] <;> decide
  have b := size_subset nd s
  rw [d.hb.2.2.1] at b
  exact (show ¬(20 ≤ 19) by decide) b

private theorem Band.admits_at (d : Band qs i j a q h A) {e : Int}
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
    (d : Band qs i j a q h A) (sub : T qs i a ⊆ ts) (sr : Rb qs j q ⊆ rs)
    (ok : works cs ts rs = true) :
    ∃ c ∈ cs, T qs i a ⊆ c.xs ∧ Rb qs j q ⊆ c.ys := by
  have len := size_subset (show (Rb qs j q).Nodup from shifted_nd _ _ _) sr
  rw [d.r_len] at len
  simp only [works,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨c,hc,tx,ry⟩ := ok.resolve_left (by omega)
  exact ⟨c,hc,fun _ h => tx _ (sub h),fun _ h => ry _ (sr h)⟩

theorem Band.trial (d : Band qs i j a q h A) (ck : Checked A.toNat) :
    ∃ c : Trial, c.check A.toNat = true ∧ T qs i a ⊆ c.xs ∧ Rb qs j q ⊆ c.ys := by
  obtain ⟨cs,good,cover⟩ := ck
  have lt : 17 ≤ (T qs i a).length := by have := d.b.tl; omega
  obtain ⟨x,hx,y,hy,bd⟩ := ends lt
  have r := d.radius
  have px := d.oddT x hx
  have py := d.oddT y hy
  have lo := (bd x hx).2
  have mm : x.natAbs ∈ odds y.natAbs := mem_odds (by omega) lo
  have big : y.natAbs ∈ odds (73-A.toNat) := mem_odds (by omega) (by omega)
  have wd : x.natAbs + 16 ≤ y.natAbs :=
    width (by omega) (shifted_nd _ _ _) lt (fun t ht => ⟨(d.oddT _ ht).1,bd t ht⟩)
  have st : T qs i a ⊆ axisT x.natAbs y.natAbs := by
    intro t ht
    have := d.oddT t ht
    exact Nineteen.signs_abs.mpr (List.mem_filter.mpr
      ⟨mem_odds (by omega) (bd t ht).2,decide_eq_true (bd t ht).1⟩)
  have sr (e : Int) (he : e=0 ∨ e ∉ Hb qs i j a q) :
      Rb qs j q ⊆ axisR A.toNat x.natAbs y.natAbs e := by
    intro u hu
    have := d.oddR u hu
    refine List.mem_filter.mpr ⟨Nineteen.signs_abs.mpr (mem_odds (by omega) (by omega)),?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨d.admits_at he hx hu,d.admits_at he hy hu⟩
  have h0 := List.all_eq_true.mp (List.all_eq_true.mp cover _ big) _ mm
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h0
  rcases h0 with (bad|ok)|alts
  · omega
  · obtain ⟨c,hc,sub⟩ := choose d st (sr 0 (.inl rfl)) ok
    exact ⟨c,good _ hc,sub⟩
  · obtain ⟨e,he,ne⟩ := d.hole
    obtain ⟨c,hc,sub⟩ := choose d st (sr e (.inr ne)) (List.all_eq_true.mp alts _ he)
    exact ⟨c,good _ hc,sub⟩

end Queen75.Third
