import Queen75.Eq19Lower
import Queen75.Eq19Reduction
import Queen75.FourthLabels

/-!
# Truncated energy excludes nearby column centres

The opposite parity classes have independent column centres and
one row centre. Every queen pays for its two coordinate penalties
through its two diagonal squares, even if a square is truncated at
784. Each prescribed list of seventeen labels costs only 1632.
-/
namespace Queen75.Eq19
open Queen75.Spacing

private def charge (z : Int) := min 784 (z*z)
private def cost (zs : List Int) := (zs.map charge).sum

private theorem join (l m : List Int) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons z l ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Int.add_assoc]

private theorem cap {l : List Int} (m : Large.kernelLabels ⊆ l) (len : l.length = 19) :
    cost l ≤ 3200 := by
  obtain ⟨r,pr⟩ := Even.extraction _ _ (show Large.kernelLabels.Nodup by decide) m
  have e := pr.length_eq
  rw [List.length_append,show Large.kernelLabels.length = 17 by rfl] at e
  rw [cost,Even.perm_sum (pr.map charge),List.map_append,join,
    show (Large.kernelLabels.map charge).sum = 1632 by decide]
  match r with
  | [x,y] => simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,charge]; omega
  | [] | [_] | _::_::_::_ => simp only [List.length_cons,List.length_nil] at e; omega

private theorem pay (q : Cell) (p₀ p₁ r t : Int) (ht : t=p₀ ∨ t=p₁) :
    2 * (penalty p₀ p₁ q.1 + penalty r r q.2) ≤
      charge (shift r q.2-shift t q.1) + charge (shift r q.2+shift t q.1) := by
  let x := shift t q.1
  let y := shift r q.2
  have ix : penalty p₀ p₁ q.1 ≤ 196 ∧ penalty p₀ p₁ q.1 ≤ x*x := by
    unfold penalty x shift
    rcases ht with rfl|rfl <;> omega
  have iy : penalty r r q.2 ≤ 196 ∧ penalty r r q.2 ≤ y*y := by
    unfold penalty y shift
    omega
  have sq (z : Int) : 0 ≤ z*z := by rw [← Int.natAbs_mul_self]; omega
  have := sq (y-x)
  have := sq (y+x)
  have eq : (y-x)*(y-x) + (y+x)*(y+x) = 2*(x*x+y*y) := by
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add]
    omega
  change _ ≤ charge (y-x) + charge (y+x)
  unfold charge
  omega

private def fees (qs : List Cell) (p₀ p₁ q : Int) :=
  ((qs.map Prod.fst).map (penalty p₀ p₁)).sum +
    ((qs.map Prod.snd).map (penalty q q)).sum

private theorem all_pay (qs : List Cell) (p₀ p₁ q t : Int) (ht : t=p₀ ∨ t=p₁) :
    2 * fees qs p₀ p₁ q ≤
      cost (D (qs.map (move t q))) + cost (S (qs.map (move t q))) := by
  induction qs with
  | nil => exact Int.le_refl _
  | cons u qs ih =>
    have := pay u p₀ p₁ q t ht
    simp only [fees,cost,D,S,move,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem partition (qs : List Cell) :
    (tint qs 0 ++ tint qs 1).Perm qs := by
  have h : (fun q => !(squareSum q % 2 == 1)) = (fun q => squareSum q % 2 == 0) := by
    funext q
    have hi : squareSum q % 2 = 0 ∨ squareSum q % 2 = 1 := by omega
    rcases hi with hi|hi <;> simp [hi]
  have p := List.filter_append_perm (fun q => squareSum q % 2 == 1) qs
  rw [h] at p
  exact p

private theorem split_fees (qs : List Cell) (p₀ p₁ q : Int) :
    fees (tint qs 0) p₀ p₁ q + fees (tint qs 1) p₀ p₁ q = fees qs p₀ p₁ q := by
  have x := Even.perm_sum (((partition qs).map Prod.fst).map (penalty p₀ p₁))
  have y := Even.perm_sum (((partition qs).map Prod.snd).map (penalty q q))
  simp only [List.map_append,join] at x y
  unfold fees
  omega

theorem near_impossible {qs : List Cell} {p₀ p₁ q : Int} (h : Board qs)
    (kd₀ : Large.kernelLabels ⊆ diff qs 0 p₀ q)
    (ks₀ : Large.kernelLabels ⊆ plus qs 0 p₀ q)
    (kd₁ : Large.kernelLabels ⊆ diff qs 1 p₁ q)
    (ks₁ : Large.kernelLabels ⊆ plus qs 1 p₁ q)
    (close : -3 ≤ p₀-p₁ ∧ p₀-p₁ ≤ 3) : False := by
  obtain ⟨⟨u,xs,_,_,nx,px⟩,⟨v,ys,_,_,ny,py⟩⟩ := h.repeats
  have xl := (lower px nx (by rw [List.length_map,h.length]) close).1
  have yl := (lower (p:=q) (q:=q) py ny (by rw [List.length_map,h.length]) (by omega)).2 rfl
  have lo : 6610 ≤ fees qs p₀ p₁ q := by unfold fees; omega
  have len (i : Nat) : (tint qs i).length = 19 := h.size _ (by omega)
  have c₀ := cap kd₀ (by simp only [diff,D,List.length_map,len])
  have d₀ := cap ks₀ (by simp only [plus,S,List.length_map,len])
  have c₁ := cap kd₁ (by simp only [diff,D,List.length_map,len])
  have d₁ := cap ks₁ (by simp only [plus,S,List.length_map,len])
  have a := all_pay (tint qs 0) p₀ p₁ q p₀ (.inl rfl)
  have b := all_pay (tint qs 1) p₀ p₁ q p₁ (.inr rfl)
  have := split_fees qs p₀ p₁ q
  unfold diff at c₀ c₁
  unfold plus at d₀ d₁
  omega

end Queen75.Eq19

