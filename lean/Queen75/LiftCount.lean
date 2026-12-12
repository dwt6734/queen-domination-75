import Queen75.Lift

/-!
# Counting the reflected columns

In the original centred coordinates the residual entries are the actual
repeat occurrences followed by the added columns. With 40 columns their
sum is 78 times the translation parameter. If this parameter is 1, the
three entries are at most 39 and their sum is 78, so they are all
nonnegative. The opposite sign follows by reflection.
-/
namespace Queen75.Lift
open Queen75.Full Queen75.Even Queen75.Imbalance

private theorem mirror_zero (xs : List Int) : (mirror xs).sum = 0 := by
  let l := mirror xs
  have sub : l ⊆ l.map Neg.neg :=
    fun x hx => List.mem_map.mpr ⟨-x,mirror_symm xs x hx,Int.neg_neg x⟩
  have nd : l.Nodup := nd_distinct _
  obtain ⟨w,hp⟩ := extraction _ _ nd sub
  have len := hp.length_eq
  rw [List.length_map,List.length_append] at len
  rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil] at hp
  have neg (a : List Int) : (a.map Neg.neg).sum = -a.sum := by
    induction a with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,ih]; omega
  have := perm_sum hp
  rw [neg] at this
  change l.sum = 0
  omega

/-- All virtual columns come from the parity class other than the
fully reflected class. In the original coordinates each is 2t-z
for an actual board column z and none equals the reflection centre. -/
private theorem added {qs : List Cell} {t : Int} (d : Base qs t) :
    ∃ (w : List Int) (i : Int), (cols qs ++ w).Perm ((E qs t).map (·+t)) ∧
      ∀ x ∈ w, -37 ≤ 2*t-x ∧ 2*t-x ≤ 37 ∧ x ≠ t ∧ x%2=i := by
  have nd : (U qs t).Nodup := by
    rw [U,List.Nodup,List.pairwise_map]
    exact (cols_nd qs).imp (by intro x y h e; apply h; omega)
  have sub : U qs t ⊆ E qs t := fun _ h => mem_mirror.mpr (.inl h)
  obtain ⟨v,p⟩ := extraction _ _ nd sub
  have n : (E qs t).Nodup := nd_distinct _
  have dis := (List.pairwise_append.mp (p.nodup n)).2.2
  obtain ⟨i,ii,ii',_,big⟩ := d.big
  refine ⟨v.map (·+t),1-i,?_,?_⟩
  · have h := p.symm.map (·+t)
    simpa [U,List.map_append,List.map_map,Function.comp_def] using h
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have actual : z ∉ U qs t := fun h => dis _ h _ hz rfl
    have hz' : z ∈ E qs t := p.symm.subset (List.mem_append.mpr (.inr hz))
    have hn := (mem_mirror.mp hz').resolve_left actual
    have nz : z ≠ 0 := by intro he; subst z; exact actual (by simpa using hn)
    have hi : (z+t)%2 ≠ i := fun h =>
      actual (big z (List.mem_filter.mpr ⟨hz',beq_iff_eq.mpr h⟩))
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hn
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have := (vacant_mem.mp hj).1
    omega

private theorem sq37 {x : Int} (hb : -37 ≤ x ∧ x ≤ 37) :
    0 ≤ x*x ∧ x*x ≤ 1369 := by
  have u := Int.mul_nonneg (show 0 ≤ 37-x by omega) (show 0 ≤ 37+x by omega)
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm x 37] at u
  have h : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  omega

private theorem sq39 {x : Int} (hx : 0 ≤ x) (hb : x ≤ 39) :
    x ≤ x*x ∧ x*x ≤ x*39 := by
  refine ⟨?_,Int.mul_le_mul_of_nonneg_left hb hx⟩
  by_cases h : x=0
  · simp [h]
  have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) hx
  simpa using u

private theorem triple_pos {x y z : Int} (hx : x ≤ 39) (hy : y ≤ 39) (hz : z ≤ 39)
    (hs : x+y+z=78) : 78 ≤ x*x+y*y+z*z ∧ x*x+y*y+z*z ≤ 3042 := by
  have a := sq39 (by omega) hx
  have b := sq39 (by omega) hy
  have c := sq39 (by omega) hz
  omega

private theorem triple {r : List Int} {t : Int} (n : r.length = 3) (s : r.sum = 78*t)
    (h : ∀ x ∈ r, (-37 ≤ x ∧ x ≤ 37) ∨ (-37 ≤ 2*t-x ∧ 2*t-x ≤ 37)) :
    -1 ≤ t ∧ t ≤ 1 ∧ 0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300 := by
  match r with
  | [] | [_] | [_,_] => simp at n
  | _::_::_::_::_ => simp only [List.length_cons] at n; omega
  | [x,y,z] =>
    have a := h x (by simp)
    have b := h y (by simp)
    have c := h z (by simp)
    simp only [List.sum_cons,List.sum_nil,Int.add_zero] at s
    simp only [sq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rcases (show t=0 ∨ t=1 ∨ t= -1 by omega) with rfl|rfl|rfl
    · have u := sq37 (x:=x) (by omega)
      have v := sq37 (x:=y) (by omega)
      have w := sq37 (x:=z) (by omega)
      omega
    · have u := triple_pos (x:=x) (y:=y) (z:=z) (by omega) (by omega) (by omega) (by omega)
      omega
    · have u := triple_pos (x:= -x) (y:= -y) (z:= -z)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Int.neg_mul_neg] at u
      omega

private theorem two {l : List Int} (h : l.length = 2) : ∃ a b, l = [a,b] := by
  match l with
  | [] => contradiction
  | [_] => simp at h
  | [a,b] => exact ⟨a,b,rfl⟩
  | _::_::_::_ => simp only [List.length_cons] at h; omega

/-- With one virtual column the sum identity forces that column to
be the reflection centre. With two virtual columns their common parity
makes the residual sum even. -/
private theorem short {r w : List Int} {n : Nat} {i t : Int}
    (hr : r.length = 0 ∨ r.length = 2)
    (br : ∀ x ∈ r, -37 ≤ x ∧ x ≤ 37)
    (bw : ∀ x ∈ w, -37 ≤ 2*t-x ∧ 2*t-x ≤ 37 ∧ x ≠ t ∧ x%2=i)
    (hl : r.length+w.length+37 = n) (hn : n < 40)
    (hs : r.sum+w.sum = (n:Int)*t + 38*t) :
    t=0 ∧ (n=37 ∨ n=39) := by
  rcases hr with he|he
  · rw [List.eq_nil_of_length_eq_zero he,List.sum_nil] at hs
    rcases (show w.length=0 ∨ w.length=1 ∨ w.length=2 by omega) with hw|hw|hw
    · have e : n=37 := by omega
      rw [List.eq_nil_of_length_eq_zero hw,List.sum_nil,e] at hs
      omega
    · have e : n=38 := by omega
      obtain ⟨a,h⟩ := List.length_eq_one_iff.mp hw
      have ha := bw a (by rw [h]; simp)
      rw [h,List.sum_cons,List.sum_nil,e] at hs
      omega
    · have e : n=39 := by omega
      obtain ⟨a,b,h⟩ := two hw
      have ha := bw a (by rw [h]; simp)
      have hb := bw b (by rw [h]; simp)
      rw [h,List.sum_cons,List.sum_cons,List.sum_nil,e] at hs
      omega
  · have e : n=39 := by omega
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨a,b,h⟩ := two he
    have ha := br a (by rw [h]; simp)
    have hb := br b (by rw [h]; simp)
    rw [h,List.sum_cons,List.sum_cons,List.sum_nil,hw,List.sum_nil,e] at hs
    omega

/-- The moment correction for the extended grid, or an unshifted
symmetric set of 37, 38 or 39 columns. With 38 columns there are
no added points. -/
theorem Base.count_all {qs : List Cell} {t : Int} (d : Base qs t) :
    ((E qs t).length = 40 ∧ ∃ r : List Int,
      -1 ≤ t ∧ t ≤ 1 ∧ r.length = 3 ∧ r.sum = 78*t ∧
      0 ≤ sq r - 78*t*t ∧ sq r - 78*t*t ≤ 4300 ∧
      sq (E qs t) + sq (qX qs) = 35150 + sq r - 40*t*t) ∨
    (t = 0 ∧ ((E qs t).length = 37 ∨ (E qs t).length = 39)) ∨
    (t = 0 ∧ (E qs t).length = 38 ∧ (cols qs).length = 38) := by
  obtain ⟨r,_,br,hr,sr,er⟩ := Full.accounting (ts := qs.map Prod.fst) (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (d.ok.2 q hq).1)
  rw [List.length_map,d.len] at hr
  change (qX qs).sum + (cols qs).sum = r.sum at sr
  change sq (qX qs) + sq (cols qs) = 35150 + sq r at er
  have orig : (cols qs).length = (vacant 75 (qs.map Prod.fst)).length := by
    simp [cols,axis]
  obtain ⟨w,i,p,bw⟩ := added d
  have l := p.length_eq
  rw [List.length_map,List.length_append] at l
  have rl : r.length+w.length+37 = (E qs t).length := by omega
  obtain ⟨ps,pe⟩ := perm_moments p
  obtain ⟨ls,le⟩ := sq_translation (E qs t) t
  have z : (E qs t).sum = 0 := mirror_zero _
  rw [ls,z,Int.zero_add] at ps
  rw [d.qsum] at sr
  have hs : r.sum+w.sum = ((E qs t).length:Int)*t + 38*t := by omega
  have u := d.upper
  by_cases en : (E qs t).length = 40
  · left
    obtain ⟨s,e⟩ := perm_moments (List.Perm.refl (r ++ w))
    have nr : (r ++ w).length = 3 := by rw [List.length_append]; omega
    have tr : (r ++ w).sum = 78*t := by rw [en] at hs; omega
    have hb : ∀ a ∈ r ++ w, (-37 ≤ a ∧ a ≤ 37) ∨ (-37 ≤ 2*t-a ∧ 2*t-a ≤ 37) := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact .inl (br a ha)
      · exact .inr ⟨(bw a ha).1,(bw a ha).2.1⟩
    obtain ⟨lo,hi,nn,cap⟩ := triple nr tr hb
    refine ⟨en,r ++ w,lo,hi,nr,tr,nn,cap,?_⟩
    rw [le,z,Int.mul_zero,Int.mul_zero,en] at pe
    rw [Int.mul_assoc 40]
    omega
  · by_cases one : r.length = 1
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      have ha := br a List.mem_cons_self
      simp only [List.sum_cons,List.sum_nil,Int.add_zero] at hs
      rcases (show w.length = 0 ∨ w.length = 1 by omega) with hw|hw
      · have he : (E qs t).length = 38 := by omega
        rw [List.eq_nil_of_length_eq_zero hw,List.sum_nil,he] at hs
        exact .inr (.inr ⟨by omega,he,by omega⟩)
      · have he : (E qs t).length = 39 := by omega
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hw
        have hb := bw b List.mem_cons_self
        rw [List.sum_cons,List.sum_nil,he] at hs
        exact .inr (.inl ⟨by omega,.inr he⟩)
    · have rh : r.length = 0 ∨ r.length = 2 := by omega
      exact .inr (.inl (short rh br bw rl (by omega) hs))

end Queen75.Lift
