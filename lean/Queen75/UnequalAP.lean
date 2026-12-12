import Queen75.LargeSquare
import Queen75.Complete
import Queen75.IntRing

/-!
## Certifying the nine-element axis by a fourth-degree cost

The six inner sites have negative cost, the four endpoints have zero
cost and all other sites of the prescribed parity have positive cost.
An axis containing all six inner sites and three endpoints minimizes
the total cost.  Its sum determines the missing endpoint.
-/
namespace Queen75.Unequal
open Queen75.Even Queen75.ZI
set_option maxHeartbeats 3000000

def ap (h : Nat) : List Int :=
  let z : Int := h
  [z,-z,z+2,-(z+2),z+4,-(z+4),z+6,-(z+6),z+8,-(z+8)]

def inner (h : Nat) : List Int :=
  let z : Int := h
  [z+2,-(z+2),z+4,-(z+4),z+6,-(z+6)]

private def cost (h : Nat) (x : Int) :=
  (x^2-(h:Int)^2) * (x^2-((h:Int)+8)^2)

private theorem cost_factor (h : Nat) (x : Int) :
    cost h x =
      let z := if 0 ≤ x then x else -x
      ((z-h)*(z+h))*((z-((h:Int)+8))*(z+((h:Int)+8))) := by
  unfold cost
  split <;> int_ring

private theorem cost_le {h : Nat} {x : Int} (mem : x ∈ ap h) :
    cost h x ≤ 0 := by
  simp only [ap,List.mem_cons,List.not_mem_nil,or_false] at mem
  rw [cost_factor]
  split <;> exact Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.mul_nonneg (by omega) (by omega))
    (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))

private theorem cost_out {h : Nat} {x : Int} (pos : 1 ≤ h)
    (px : x%2=(h:Int)%2) (n : x ∉ inner h) :
    0 ≤ cost h x ∧ (cost h x = 0 → x ∈ ap h) := by
  by_cases m : x ∈ ap h
  · have e : x = h ∨ x = -(h:Int) ∨ x = (h:Int)+8 ∨ x = -((h:Int)+8) := by
      simp only [ap,inner,List.mem_cons,List.not_mem_nil,or_false] at m n
      omega
    refine ⟨?_,fun _ => m⟩
    have z : cost h x = 0 := by
      rcases e with rfl|rfl|rfl|rfl <;> unfold cost <;> int_ring
    omega
  · have gt : 0 < cost h x := by
      simp only [ap,List.mem_cons,List.not_mem_nil,or_false] at m
      rw [cost_factor]
      let z := if 0 ≤ x then x else -x
      have nz : 0 ≤ z := by unfold z; split <;> omega
      have d : z < (h:Int) ∨ (h:Int)+8 < z := by unfold z; split <;> omega
      change 0 < ((z-h)*(z+h))*((z-((h:Int)+8))*(z+((h:Int)+8)))
      rcases d with d|d
      · exact Int.mul_pos_of_neg_of_neg
          (Int.mul_neg_of_neg_of_pos (by omega) (by omega))
          (Int.mul_neg_of_neg_of_pos (by omega) (by omega))
      · exact Int.mul_pos (Int.mul_pos (by omega) (by omega))
          (Int.mul_pos (by omega) (by omega))
    exact ⟨by omega,by omega⟩

private theorem total_cost (h : Nat) (l : List Int) :
    (l.map (cost h)).sum = fourth l - ((h:Int)^2 + ((h:Int)+8)^2)*sq l +
      (l.length:Int)*(h:Int)^2*((h:Int)+8)^2 := by
  induction l with
  | nil => simp [sq,fourth]
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,Int.natCast_one]
    simp only [cost,fourth,sq,List.map_cons,List.sum_cons]
    int_ring

private theorem mapped_add (f : Int → Int) (l r : List Int) :
    ((l++r).map f).sum = (l.map f).sum + (r.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
    omega

private theorem nonpos_sum {h : Nat} {l : List Int} (s : l ⊆ ap h) :
    (l.map (cost h)).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun _ a => s (.tail _ a))
    have := cost_le (s (.head _))
    rw [List.map_cons,List.sum_cons]
    omega

private theorem zero_sum {h : Nat} (pos : 1 ≤ h) (l : List Int)
    (p : ∀ x ∈ l, x%2=(h:Int)%2 ∧ x ∉ inner h) :
    0 ≤ (l.map (cost h)).sum ∧ ((l.map (cost h)).sum ≤ 0 → l ⊆ ap h) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := ih (fun y hy => p y (.tail _ hy))
    obtain ⟨c,d⟩ := p x (.head _)
    obtain ⟨e,f⟩ := cost_out pos c d
    rw [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro lim y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact f (by omega)
    · exact b (by omega) m

private theorem missing {h : Nat} {l : List Int} (n : l.Nodup)
    (sz : l.length = 9) (s : l ⊆ ap h) : ∃ z, (ap h).Perm (z::l) := by
  obtain ⟨r,p⟩ := extraction l _ n s
  have e := p.length_eq
  rw [show (ap h).length = 10 by rfl, List.length_append,sz] at e
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  exact ⟨z,p.trans List.perm_append_comm⟩

theorem ap_unique {xs ys : List Int} {h : Nat} (pos : 1 ≤ h)
    (nx : xs.Nodup) (ny : ys.Nodup) (lx : xs.length=9) (ly : ys.length=9)
    (px : ∀ x ∈ xs, x%2=(h:Int)%2) (_py : ∀ y ∈ ys, y%2=(h:Int)%2)
    (es : xs.sum=ys.sum) (eq : Even.sq xs=Even.sq ys)
    (ef : ZI.fourth xs=ZI.fourth ys) (sub : ys ⊆ ap h) (inc : inner h ⊆ ys) :
    xs.Perm ys := by
  let f := (inner h).contains
  let m := xs.filter f
  let l := xs.filter (fun x => !f x)
  have pm : (m ++ l).Perm xs := List.filter_append_perm f xs
  have nm : m.Nodup := nx.sublist List.filter_sublist
  have sm : m ⊆ ys := fun _ a => inc (List.contains_iff_mem.mp (List.mem_filter.mp a).2)
  obtain ⟨r,pr⟩ := extraction m ys nm sm
  have sr : r ⊆ ap h := fun _ a => sub (pr.mem_iff.mpr (List.mem_append_right m a))
  have p : ∀ x ∈ l, x%2=(h:Int)%2 ∧ x ∉ inner h := by
    intro x hx
    obtain ⟨xmem,test⟩ := List.mem_filter.mp hx
    exact ⟨px _ xmem,by simpa [f] using test⟩
  have e : (xs.map (cost h)).sum = (ys.map (cost h)).sum := by
    rw [total_cost,total_cost,lx,ly,eq,ef]
  rw [← perm_sum (pm.map (cost h)), perm_sum (pr.map (cost h)),mapped_add,mapped_add] at e
  have := nonpos_sum sr
  have sl := (zero_sum pos l p).2 (by omega)
  have sx : xs ⊆ ap h := by
    intro x hx
    rcases List.mem_append.mp (pm.mem_iff.mpr hx) with a|a
    · exact sub (sm a)
    · exact sl a
  obtain ⟨x,u⟩ := missing nx lx sx
  obtain ⟨y,v⟩ := missing ny ly sub
  have s := perm_sum (u.symm.trans v)
  rw [List.sum_cons,List.sum_cons,es] at s
  have e : x = y := by omega
  subst x
  exact (u.symm.trans v).cons_inv

end Queen75.Unequal
