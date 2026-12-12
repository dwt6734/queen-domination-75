import Queen75.ThirdQuotas

/-!
# Part III. Two subgrids with the same labels

When the split is 9+9 on both label directions and rows, reflection
gives the same centre on two disjoint column residues. This is impossible
because those columns are negatives of each other.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI

private theorem unique_shift {ds ss : List Int} {h k : Int}
    (ld : ds.length=9) (a : ∀ d : Int, d ∈ ds ↔ d+h ∈ ss)
    (b : ∀ d : Int, d ∈ ds ↔ d+k ∈ ss) : h=k := by
  letI : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨by intros; omega⟩
  cases e : ds.max? with
  | none =>
    have := List.max?_eq_none_iff.mp e
    simp [this] at ld
  | some t =>
    obtain ⟨mt,hi⟩ := (List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
      (by intros; omega) (fun _ _ _ => Int.max_le)).mp e
    have p := hi (t+h-k) ((b _).mpr (by rw [Int.sub_add_cancel]; exact (a _).mp mt))
    have q := hi (t+k-h) ((a _).mpr (by rw [Int.sub_add_cancel]; exact (b _).mp mt))
    omega

private theorem sum_append (x y : List Int) : (x++y).sum=x.sum+y.sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private theorem odd_sum (xs : List Int) (z : Int) (p : z%2=1)
    (e : ∀ x ∈ xs, x%4=z%4) : xs.sum%4 = ((xs.length:Int)*z)%4 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := e x (.head _)
    have u := ih (fun y hy => e _ (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,List.sum_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

private theorem no_balanced {xs ys zs ws ds ss : List Int} {z : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup) (nw : ws.Nodup)
    (lx : xs.length=10) (ly : ys.length=9) (lz : zs.length=10) (lw : ws.length=9)
    (ld : ds.length=9) (ls : ss.length=9)
    (p : z%2=1) (e : ∀ x ∈ xs, x%4=z%4) (zero : xs.sum+zs.sum=0)
    (c : Cover xs ys ds ss) (d : Cover zs ws ds ss) : False := by
  obtain ⟨h,m,_,a⟩ := reflect nx ny c (by omega) (.inr ⟨.inl ld,by omega,.inl (by omega)⟩)
  obtain ⟨k,n,_,b⟩ := reflect nz nw d (by omega) (.inr ⟨.inl ld,by omega,.inl (by omega)⟩)
  have q := unique_shift ld a b
  have s := odd_sum xs z p e
  rw [lx] at s m
  rw [lz] at n
  omega

variable {qs : List Cell} {i j : Nat} {a : Int}

structure Rectangles (qs : List Cell) (i j : Nat) (a z r d s : Int) : Prop where
  b : Start qs i j a
  o : OddType qs i j a
  pz : z%2=1
  pr : r%2=0
  pd : d%4=(r-z)%4
  ps : s%4=(r+z)%4
  x : (part4 (X qs i a) z).length=10
  x' : (part4 (X qs i a) (z+2)).length=10
  rsum : (part4 (R qs j) r).length + (part4 (R qs j) (r+2)).length = 18
  lower : 9 ≤ (part4 (R qs j) r).length
  upper : (part4 (R qs j) r).length ≤ 10
  supply : (part4 (D qs i j a) d).length + (part4 (S qs i j a) s).length=18
  first : Cover (part4 (X qs i a) z) (part4 (R qs j) r)
    (part4 (D qs i j a) d) (part4 (S qs i j a) s)
  second : Cover (part4 (X qs i a) (z+2)) (part4 (R qs j) (r+2))
    (part4 (D qs i j a) d) (part4 (S qs i j a) s)

theorem Start.rectangles (b : Start qs i j a) (o : OddType qs i j a) :
    ∃ z r d s : Int, Rectangles qs i j a z r d s := by
  obtain ⟨r0,r1,r2,u,_⟩ := b.odd_R o
  obtain ⟨l,m,_⟩ := b.odd_labels o
  unfold U V at u
  obtain ⟨r,pr,rl,ru⟩ : ∃ r : Int, r%2=0 ∧ 9 ≤ (part4 (R qs j) r).length ∧
      (part4 (R qs j) r).length ≤ 10 := by
    by_cases h : 9 ≤ (part4 (R qs j) 0).length
    · exact ⟨0,rfl,h,r1⟩
    · exact ⟨2,rfl,by omega,r2⟩
  obtain ⟨d,s,pd,ps,ds⟩ : ∃ d s : Int, d%2=1 ∧ s=4-d ∧
      (part4 (D qs i j a) d).length+(part4 (S qs i j a) s).length=18 := by
    rcases u with e|e
    · exact ⟨1,3,rfl,rfl,by omega⟩
    · exact ⟨3,1,rfl,rfl,by omega⟩
  let z := r-d
  have pz : z%2=1 := by unfold z; omega
  have x10 (t : Int) (e : t%2=1) : (part4 (X qs i a) t).length=10 := by
    rcases (show t%4=1%4 ∨ t%4=3%4 by omega) with e|e
    · rw [part4_eq _ e]; exact (b.odd_X o).1
    · rw [part4_eq _ e]; exact (b.odd_X o).2
  have tr := part4_total r (fun t ht => (b.rp t ht).trans pr.symm)
  rw [b.rl] at tr
  have eqd : d%4=(r-z)%4 := by unfold z; omega
  have eqs : s%4=(r+z)%4 := by unfold z; omega
  exact ⟨z,r,d,s,b,o,pz,pr,eqd,eqs,x10 z pz,x10 _ (by omega),tr,rl,ru,ds,
    part_cover b.xr z r d s eqd.symm eqs.symm,
    part_cover b.xr (z+2) (r+2) d s (by omega) (by omega)⟩

variable {z r d s : Int}

theorem Rectangles.counts (w : Rectangles qs i j a z r d s) :
    ((part4 (D qs i j a) d).length=9 ∧ (part4 (S qs i j a) s).length=9) ∨
    ((part4 (D qs i j a) d).length=8 ∧ (part4 (S qs i j a) s).length=10) ∨
    ((part4 (D qs i j a) d).length=10 ∧ (part4 (S qs i j a) s).length=8) := by
  obtain ⟨l,m,_⟩ := w.b.odd_labels w.o
  have u := (w.b.odd_R w.o).2.2.2.1
  have v := (w.b.odd_T w.o).2.2.1
  unfold U V at *
  have h := w.supply
  have := w.pz
  have := w.pr
  have := w.pd
  have := w.ps
  rcases (show d%4=1%4 ∧ s%4=3%4 ∨ d%4=3%4 ∧ s%4=1%4 by omega) with
    ⟨e,f⟩|⟨e,f⟩ <;>
    rw [part4_eq (D qs i j a) e,part4_eq (S qs i j a) f] at h ⊢ <;> omega

theorem Rectangles.regular (w : Rectangles qs i j a z r d s)
    (tot : U qs i j a+V qs i j a=19) :
    (part4 (D qs i j a) d).length=9 ∧ (part4 (S qs i j a) s).length=9 := by
  obtain ⟨l,m,_⟩ := w.b.odd_labels w.o
  unfold U V at tot
  have h := w.supply
  have := w.pz
  have := w.pr
  have := w.pd
  have := w.ps
  rcases (show d%4=1%4 ∧ s%4=3%4 ∨ d%4=3%4 ∧ s%4=1%4 by omega) with
    ⟨e,f⟩|⟨e,f⟩ <;>
    rw [part4_eq (D qs i j a) e,part4_eq (S qs i j a) f] at h ⊢ <;> omega

theorem Rectangles.no_nine (w : Rectangles qs i j a z r d s)
    (ld : (part4 (D qs i j a) d).length=9) : (part4 (R qs j) r).length=10 := by
  have u := w.lower
  have v := w.upper
  have t := w.rsum
  have l := w.supply
  have nx : (X qs i a).Nodup := w.b.ax.nd
  have nr : (R qs j).Nodup := shifted_nd _ _ _
  have p : ∀ x ∈ X qs i a, x%2=z%2 :=
    fun x hx => (w.b.xb x hx).2.2.trans (w.o.1.trans w.pz.symm)
  have h := Even.perm_sum (part4_perm z p)
  rw [sum_append] at h
  have k : (X qs i a).sum=0 := w.b.ax.sum
  by_cases e : (part4 (R qs j) r).length=10
  · exact e
  exact (no_balanced (part4_nd nx z) (part4_nd nr r) (part4_nd nx (z+2))
    (part4_nd nr (r+2)) w.x (by omega) w.x' (by omega) ld (by omega) w.pz
    (fun _ hx => (part4_mem.mp hx).2) (h.trans k) w.first w.second).elim

theorem Rectangles.alternative (w : Rectangles qs i j a z r d s) :
    ((part4 (R qs j) r).length=10 ∧ (part4 (R qs j) (r+2)).length=8 ∧
      (part4 (D qs i j a) d).length=9 ∧ (part4 (S qs i j a) s).length=9) ∨
    ((T qs i a).length=17 ∧ (part4 (R qs j) r).length=9 ∧
      (part4 (R qs j) (r+2)).length=9 ∧
      (((part4 (D qs i j a) d).length=8 ∧ (part4 (S qs i j a) s).length=10) ∨
       ((part4 (D qs i j a) d).length=10 ∧ (part4 (S qs i j a) s).length=8))) := by
  have u := w.lower
  have v := w.upper
  have t := w.rsum
  have r0 := (w.b.odd_R w.o).2.2.2.2
  have t18 := (w.b.odd_T w.o).2.2.2
  have lt := w.b.tl
  rcases w.counts with reg|exc
  · have := w.no_nine reg.1
    exact .inl ⟨this,by omega,reg⟩
  have ne : U qs i j a+V qs i j a≠19 := by
    intro e
    have := w.regular e
    omega
  have n0 : (part4 (R qs j) 0).length=9 := by omega
  have n2 : (part4 (R qs j) 2).length=9 := by have := (w.b.odd_R w.o).1; omega
  have h : (part4 (R qs j) r).length=9 := by
    have := w.pr
    rcases (show r%4=0%4 ∨ r%4=2%4 by omega) with e|e
    · rw [part4_eq _ e]; exact n0
    · rw [part4_eq _ e]; exact n2
  exact .inr ⟨by omega,h,by omega,exc⟩

end Queen75.Third
