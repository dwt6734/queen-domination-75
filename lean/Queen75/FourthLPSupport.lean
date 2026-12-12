import Queen75.FourthLPCert

/-! # A sufficient support test for the other two vacancy axes -/
namespace Queen75.FourthLP
open Queen75.Radii (signs)
open Queen75.Third (odds axisT)

structure Range (a : Nat) (ts : List Int) : Prop where
  nd : ts.Nodup
  len : ts.length=18 ∨ ts.length=19
  bound : ∀ t ∈ ts, t%2=1 ∧ t.natAbs ≤ 75-a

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

def hit (e f z : Int) : Prop := z.natAbs ≤ 16 ∨ z=e ∨ z=f

theorem supports {a : Nat} {e f : Int} {ts rs : List Int} (t : Range a ts) (r : Range a rs)
    (h : ∀ x ∈ ts, ∀ y ∈ rs, hit e f (y-x) ∨ hit e f (y+x))
    (ck : Checked a e f) :
    ∃ c : Trial, c.check a e.natAbs f.natAbs = true ∧ ts ⊆ c.xs ∧ rs ⊆ c.ys := by
  have tl := t.len
  have rl := r.len
  obtain ⟨x,hx,z,hz,all⟩ := ends (ts:=ts) (by omega)
  let m := x.natAbs
  let M := z.natAbs
  have mx := t.bound _ hx
  have mz := t.bound _ hz
  have mM : m ≤ M := (all _ hx).2
  have pl : m%2=1 := by unfold m; omega
  have ph : M%2=1 := by unfold M; omega
  have wide := width pl t.nd (M:=M) (by omega) (fun _ hu => ⟨(t.bound _ hu).1,all _ hu⟩)
  have ax : ts ⊆ axisT m M := by
    intro u hu
    have b := all _ hu
    have := t.bound _ hu
    exact Nineteen.signs_abs.mpr (List.mem_filter.mpr
      ⟨mem_odds (by omega) b.2,decide_eq_true b.1⟩)
  have allowed (u : Int) (hu : u ∈ ts) (v : Int) (hv : v ∈ rs) :
      admits e f u v = true := by
    simpa only [admits,hit,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,or_assoc] using h u hu v hv
  have unsigned (u : Int) (hu : u ∈ ts) (v : Int) (hv : v ∈ rs) :
      admits e f u.natAbs v = true := by
    have b := allowed _ hu _ hv
    rcases Int.natAbs_eq u with eq|eq
    · rw [← eq]; exact b
    · simp only [admits,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at b ⊢
      rw [show v-(u.natAbs:Int)=v+u by omega,show v+(u.natAbs:Int)=v-u by omega]
      exact b.symm
  let R := axisR a m M e f
  have ay : rs ⊆ R := by
    intro v hv
    have bv := r.bound _ hv
    exact List.mem_filter.mpr ⟨Nineteen.signs_abs.mpr (mem_odds (by omega) (by omega)),
      Bool.and_eq_true_iff.mpr ⟨unsigned _ hx _ hv,unsigned _ hz _ hv⟩⟩
  obtain ⟨cs,ok,covered⟩ := ck
  have c := List.all_eq_true.mp (List.all_eq_true.mp covered M (mem_odds ph mz.2)) m
    (mem_odds pl mM)
  have full := size_subset r.nd ay
  change rs.length ≤ (axisR a m M e f).length at full
  simp only [works,Bool.or_eq_true,decide_eq_true_eq] at c
  obtain ⟨w,mw,b⟩ := List.any_eq_true.mp ((c.resolve_left (by omega)).resolve_left (by omega))
  obtain ⟨sr,st⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨w,ok _ mw,?_,fun _ hv => List.contains_iff_mem.mp (List.all_eq_true.mp sr _ (ay hv))⟩
  intro u hu
  have tok := List.all_eq_true.mp st _ (ax hu)
  simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at tok
  refine tok.resolve_right ?_
  have s : rs ⊆ (axisR a m M e f).filter (admits e f u) := fun v hv =>
    List.mem_filter.mpr ⟨ay hv,allowed _ hu v hv⟩
  have := size_subset r.nd s
  omega

end Queen75.FourthLP
