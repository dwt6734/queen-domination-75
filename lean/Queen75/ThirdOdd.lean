import Queen75.ThirdBoard
import Queen75.FortySplit

/-!
# Part III. Odd centred columns and the four residue classes

All supplies below count multiplicities. An equality in the perimeter
estimate enforces a coefficient equation even for unequal supplies.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI Queen75.BoardReflection

private theorem top {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (lx : 0 < xs.length) (ly : 0 < ys.length)
    (e : ds.length+ss.length+2=xs.length+ys.length) :
    Unpaired.coeff ds.length ss.length ((xs.length:Int)-1)=0 := by
  have t := test_top xs ys ds ss 0 0 ((xs.length:Int)-1) (by omega) (by omega)
  rw [test_zero c] at t
  exact (Int.mul_eq_zero.mp t.symm).resolve_left (Int.mul_ne_zero (wt_ne nx lx) (wt_ne ny ly))

set_option maxHeartbeats 1500000 in
private theorem coeff_test :
    (List.range 20).all (fun d => decide (
      (d≤17 → Unpaired.coeff d (17-d) 9 ≠ 0) ∧
      (d≤17 → Unpaired.coeff d (17-d) 8 ≠ 0) ∧
      (d≤18 → Unpaired.coeff d (18-d) 9 = 0 → d%2=1) ∧
      (d≤18 → Unpaired.coeff d (18-d) 10 ≠ 0) ∧
      (Unpaired.coeff d (19-d) 9 ≠ 0) ∧ (Unpaired.coeff d (19-d) 10 ≠ 0))) = true := by
  decide +kernel

theorem quota {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (lx : 0 < xs.length) (ly : 0 < ys.length) :
    xs.length + ys.length ≤ ds.length+ss.length+2 ∧
    (xs.length=10 → 9≤ys.length → 18≤ds.length+ss.length) ∧
    (ys.length=10 → 9≤xs.length → 18≤ds.length+ss.length) ∧
    (xs.length=10 → 11≤ys.length → 20≤ds.length+ss.length) ∧
    (ys.length=10 → 11≤xs.length → 20≤ds.length+ss.length) ∧
    (ys.length=9 → 11≤xs.length → 19≤ds.length+ss.length) ∧
    (xs.length=10 → ys.length=10 → ds.length+ss.length=18 → ds.length%2=1) := by
  have m := part4_bound nx ny c lx ly
  by_cases e : ds.length+ss.length+2=xs.length+ys.length
  · by_cases big : 20 ≤ ds.length+ss.length
    · omega
    have k := top nx ny c lx ly e
    obtain ⟨p,r,s,t,u,v⟩ := of_decide_eq_true
      (List.all_eq_true.mp coeff_test ds.length (List.mem_range.mpr (by omega)))
    have a : xs.length=10 → ds.length+ss.length≠17 := by
      intro hx l
      rw [hx,show ss.length=17-ds.length by omega] at k
      exact p (by omega) k
    have b : xs.length=9 → ds.length+ss.length≠17 := by
      intro hx l
      rw [hx,show ss.length=17-ds.length by omega] at k
      exact r (by omega) k
    have d : xs.length=10 → ds.length+ss.length=18 → ds.length%2=1 := by
      intro hx l
      rw [hx,show ss.length=18-ds.length by omega] at k
      exact s (by omega) k
    have f : xs.length=11 → ds.length+ss.length≠18 := by
      intro hx l
      rw [hx,show ss.length=18-ds.length by omega] at k
      exact t (by omega) k
    have g : xs.length=10 → ds.length+ss.length≠19 := by
      intro hx l
      rw [hx,show ss.length=19-ds.length by omega] at k
      exact u k
    have h : xs.length=11 → ds.length+ss.length≠19 := by
      intro hx l
      rw [hx,show ss.length=19-ds.length by omega] at k
      exact v k
    omega
  · omega

private theorem mod_odd (qs : List Cell) (a : Int) (ap : a%2=1) :
    ((part4 (D qs 1 1 a) 1).length + (part4 (S qs 1 1 a) 1).length)%2 =
    (cellGroup qs 1 0).length%2 := by
  induction qs with
  | nil => rfl
  | cons c qs ih =>
    have e : squareSum c%2=(c.1%2+c.2%2)%2 := Nat.add_mod _ _ _
    have l := show c.1%2=0 ∨ c.1%2=1 by omega
    have r := show c.2%2=0 ∨ c.2%2=1 by omega
    rcases l with l|l <;> rcases r with r|r <;>
      simp only [D,S,diff,plus,Spacing.D,Spacing.S,groupAt,Spacing.colour,byParity,cellGroup,
        part4,List.filter_cons,e,l,r,Spacing.move,Spacing.shift] at ih ⊢ <;>
      simp at ih ⊢ <;> try exact ih
    all_goals
      simp only [List.filter_cons,Spacing.move,Spacing.shift,beq_iff_eq] at ih ⊢
      split <;> split <;> simp_all only [List.length_cons,beq_iff_eq] <;> omega

private theorem ten_odd {W : List Int} (nw : W.Nodup) (lw : W.length=20)
    (sw : Symmetric W) (pw : ∀ x ∈ W, x%2=1) :
    (part4 W 1).length=10 := by
  have f (i k : Int) (e : (-i)%4=k%4) : (part4 W i).length ≤ (part4 W k).length := by
    have n : ((part4 W i).map Neg.neg).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (part4_nd nw i).imp (by intro x y ne; change -x ≠ -y; omega)
    have s : (part4 W i).map Neg.neg ⊆ part4 W k := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm,hp⟩ := part4_mem.mp hy
      exact part4_mem.mpr ⟨sw _ hm,by omega⟩
    simpa only [List.length_map] using size_subset n s
  have a := f 1 3 (by decide)
  have b := f 3 1 (by decide)
  have e := part4_total 1 pw
  rw [show (1:Int)+2=3 by decide] at e
  omega

variable {qs : List Cell} {i j : Nat} {a : Int}

theorem Start.odd_X (b : Start qs i j a) (o : OddType qs i j a) :
    (part4 (X qs i a) 1).length=10 ∧ (part4 (X qs i a) 3).length=10 := by
  have p : ∀ x ∈ X qs i a, x%2=1 := fun x hx => (b.xb x hx).2.2.trans o.1
  have t := part4_total 1 p
  have l : (X qs i a).length=20 := b.ax.size
  have m : (part4 (X qs i a) 1).length=10 := ten_odd b.ax.nd b.ax.size b.ax.sym p
  rw [show (1:Int)+2=3 by decide] at t
  exact ⟨m,by omega⟩

theorem Start.odd_Y (b : Start qs i j a) (o : OddType qs i j a) :
    ((part4 (Y qs j) 1).length=10 ∧ (part4 (Y qs j) 3).length=9) ∨
    ((part4 (Y qs j) 1).length=9 ∧ (part4 (Y qs j) 3).length=10) := by
  have p : ∀ x ∈ X qs i a, x%2=1 := fun x hx => (b.xb x hx).2.2.trans o.1
  have f : ∀ u ∈ H qs i j a, u%2=0 := by
    intro u hu; rw [hp u hu,o.1]; decide
  have ny : (Y qs j).Nodup := shifted_nd _ _ _
  have bd := Forty.cross_bound b.ax.nd ny b.ax.size b.hl b.ax.sym p (k:=0) f (b.ax.cover _)
  have u := bd 1 (by decide)
  have v := bd 3 (by decide)
  have l := part4_total 1 (l:=Y qs j) yp
  rw [show (1:Int)+2=3 by decide,b.yl] at l
  omega

theorem Start.odd_labels (b : Start qs i j a) (o : OddType qs i j a) :
    (part4 (D qs i j a) 1).length + (part4 (D qs i j a) 3).length = 19 ∧
    (part4 (S qs i j a) 1).length + (part4 (S qs i j a) 3).length = 19 ∧
    ((part4 (D qs i j a) 1).length + (part4 (S qs i j a) 1).length)%2=1 := by
  refine ⟨(part4_total 1 (fun z hz => (b.dp z hz).trans o.1)).trans b.dl,
    (part4_total 1 (fun z hz => (b.sp z hz).trans o.1)).trans b.sl,?_⟩
  obtain ⟨_,rfl,rfl,ap,_,_,k,_⟩ := o
  rw [mod_odd qs a ap]
  change (cellGroup qs 1 0).length=9 at k
  rw [k]

end Queen75.Third
