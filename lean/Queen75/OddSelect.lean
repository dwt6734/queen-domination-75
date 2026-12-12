import Queen75.OddCheck
import Queen75.OddExtra
import Queen75.OddSym

/-!
# Choosing an exceptional-list certificate

Order the extreme points by magnitude after orienting each axis so
that its omission is positive. If the magnitudes differ by exactly
four, either sign on the shorter axis gives a genuine extreme point.
-/

namespace Queen75.OddLP
open Queen75.Large
open Queen75.FourthLP (Trial valid)

private theorem select_mark {a n : Nat} {x y : Int}
    (all : Complete a) (om : n=a ∨ n=a-18)
    (px : x ∈ pool a) (py : y ∈ pool a)
    (lower : y.natAbs ≤ x.natAbs) (upper : x.natAbs ≤ y.natAbs+4)
    (imp : n=a-18 → x.natAbs ≤ 73-a) :
    ∃ c : Trial, valid c a = true ∧
      (gain c a n n x y = true ∨ x.natAbs=y.natAbs+4 ∧ gain c a n n x (-y) = true) := by
  obtain ⟨l,delivery,marks⟩ := all
  have test := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp marks n
    (by simpa using om)) x px) y py
  have get (z : Int) (h : ((n:Int),x,z) ∈ l.flatten) :
      ∃ c, valid c a = true ∧ gain c a n n x z = true := by
    obtain ⟨ms,hm,hs⟩ := List.mem_flatten.mp h
    obtain ⟨c,vc,gs⟩ := delivery ms hm
    exact ⟨c,vc,List.all_eq_true.mp gs _ hs⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.and_eq_true,beq_iff_eq] at test
  rcases test with (bad|one)|⟨gap,two⟩
  · omega
  · obtain ⟨c,v,h⟩ := get y one
    exact ⟨c,v,.inl h⟩
  · obtain ⟨c,v,h⟩ := get (-y) two
    exact ⟨c,v,.inr ⟨gap,h⟩⟩

private def orient (m x : Int) := if m<0 then -x else x

private theorem orient_abs (m x : Int) : (orient m x).natAbs = x.natAbs := by
  unfold orient
  split <;> simp

private theorem orient_neg (m x : Int) : orient m (-x) = -orient m x := by
  unfold orient
  split <;> simp

private theorem in_pool {a : Nat} {ts : List Int} {x : Int}
    (r : Range a ts) (u : Top ts x) (hx : 18 ≤ x.natAbs) (m : Int) :
    orient m x ∈ pool a := by
  have := r.bound _ u.mem
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · apply List.mem_cons_of_mem
    rw [Nineteen.signs_abs,orient_abs]
    exact List.mem_map.mpr ⟨x.natAbs/2-1,List.mem_range.mpr (by omega),by omega⟩
  · rw [orient_abs]; exact hx


private theorem selected_pair {a : Nat} {ts rs : List Int} {m n x y : Int}
    (all : Complete a) (om : n.natAbs=a ∨ n.natAbs=a-18)
    (rt : Range a ts) (rr : Range a rs)
    (u : Top ts x) (v : Top rs y)
    (hx : 18 ≤ x.natAbs) (hy : 18 ≤ y.natAbs)
    (lower : y.natAbs ≤ x.natAbs) (upper : x.natAbs ≤ y.natAbs+4)
    (imp : n.natAbs=a-18 → x.natAbs ≤ 73-a)
    (opp : x.natAbs=y.natAbs+4 → Top rs (-y)) :
    ∃ c : Trial, ∃ z : Int, valid c a = true ∧ Top rs z ∧
      gain c a n.natAbs n.natAbs (orient m x) (orient n z) = true := by
  obtain ⟨c,vc,g⟩ := select_mark all om (in_pool rt u hx m) (in_pool rr v hy n)
    (by simpa only [orient_abs] using lower) (by simpa only [orient_abs] using upper) (by simpa only [orient_abs] using imp)
  rcases g with g|⟨gap,g⟩
  · exact ⟨c,y,vc,v,g⟩
  · exact ⟨c,-y,vc,opp (by simpa [orient_abs] using gap),by rw [orient_neg]; exact g⟩

private theorem selected_rev {a : Nat} {ts rs : List Int} {m n x y : Int}
    (all : Complete a) (om : n.natAbs=a ∨ n.natAbs=a-18)
    (eq : m=n ∨ m= -n) (rt : Range a ts) (rr : Range a rs)
    (u : Top ts x) (v : Top rs y)
    (hx : 18 ≤ x.natAbs) (hy : 18 ≤ y.natAbs)
    (lower : x.natAbs ≤ y.natAbs) (upper : y.natAbs ≤ x.natAbs+4)
    (imp : n.natAbs=a-18 → y.natAbs ≤ 73-a)
    (opp : y.natAbs=x.natAbs+4 → Top ts (-x)) :
    ∃ c : Trial, ∃ z : Int, valid c a = true ∧ Top ts z ∧
      gain c a n.natAbs n.natAbs (orient n y) (orient m z) = true := by
  have e : m.natAbs = n.natAbs := by omega
  rw [← e]
  exact selected_pair all (by rw [e]; exact om) rr rt v u hy hx lower upper
    (by rw [e]; exact imp) opp


theorem select {a : Nat} {ts rs d s : List Int} {m n e f g h : Int}
    (ha : a ∈ oddEnds) (all : Complete a)
    (om : n.natAbs=a ∨ n.natAbs=a-18) (eq : m=n ∨ m= -n)
    (rt : Range a ts) (rr : Range a rs)
    (cov : ZI.Cover ts rs d s)
    (pd : d.Perm (kernelLabels ++ [e,f])) (ps : s.Perm (kernelLabels ++ [g,h]))
    (imp : n.natAbs=a-18 → ∀ z ∈ ts++rs, z.natAbs ≤ 73-a) :
    ∃ c : Trial, ∃ x y : Int, valid c a = true ∧ Top ts x ∧ Top rs y ∧
      gain c a m n x y = true := by
  obtain ⟨x,y,tx,ty,hx,hy,xy,yx⟩ := tops rt rr cov pd ps
  obtain ⟨e₁,e₂⟩ := both rt rr tx ty cov pd ps
  by_cases order : y.natAbs ≤ x.natAbs
  · obtain ⟨c,z,v,tz,b⟩ := selected_pair (m:=m) all om rt rr tx ty hx hy order xy
      (fun h => imp h _ (List.mem_append.mpr (.inl tx.mem))) e₁
    exact ⟨c,x,z,v,tx,tz,by rw [normalize ha om eq c]; exact b⟩
  · obtain ⟨c,z,v,tz,b⟩ := selected_rev all om eq rt rr tx ty hx hy (by omega) yx
      (fun h => imp h _ (List.mem_append.mpr (.inr ty.mem))) e₂
    refine ⟨swap c,z,y,valid_swap v,tz,ty,?_⟩
    rw [normalize ha om eq (swap c),gain_swap]
    exact b

end Queen75.OddLP
