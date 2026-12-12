import Queen75.ExCentre
import Queen75.ExThree
import Queen75.ExPoint
import Queen75.ExCharges
import Queen75.ExFrame
import Queen75.ExLower
import Queen75.ExUpper
import Queen75.FirstReduction

/-!
# Equal colour classes are necessary on the board of order 75

For the exceptional profile, reflection leaves two possible spacings.
The modulo-three argument removes one. At spacing one, the capped
coordinate weight is at least 8280 plus the endpoint correction.
The label and perimeter estimates give at most 8218 with the same
correction. This proof allows both repeated and adjoined lines.
-/
namespace Queen75
namespace Imbalance
open Queen75.Spacing

theorem Shape.impossible {qs : List Cell} {a b A F : Int}
    (h : Shape qs a b A F 1) (dom : Dominates 75 qs) : False := by
  obtain ⟨u,v,w,y,e⟩ := h.bounds
  obtain ⟨sz,ev⟩ := h.blue_facts
  have upper := (pointwise ⟨u,v⟩ ⟨w,y⟩ e).upper ev
  rw [sz] at upper
  have pos := h.capacity_lower dom
  have low := h.charge_lower
  have boundD := allowance_bound A F (D (blue qs a b)) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have := ev p hp
    omega)
  have boundS := allowance_bound A F (S (blue qs a b)) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have := ev p hp
    omega)
  have r := h.red_charge
  omega

theorem FirstAxis.impossible {qs : List Cell} {a : Int}
    (h : FirstAxis qs a) (dom : Dominates 75 qs) : False := by
  obtain ⟨b,c⟩ := h.common
  obtain ⟨A,F,g,s⟩ := c.shape
  have one := s.spacing_one dom
  subst g
  exact s.impossible dom
end Imbalance

theorem no_exceptional {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) : ¬ Exceptional18 qs := by
  intro ex
  obtain ⟨ts,a,_,_,hd,_,h⟩ := Imbalance.orient_exceptional ok dom hk ex
  exact h.impossible hd

theorem balanced38 {qs : List Cell} (ok : Legal 75 qs)
    (dom : Dominates 75 qs) (hk : qs.length = 38) : Balanced19 qs :=
  (profile38 ok dom hk).resolve_right (no_exceptional ok dom hk)

theorem colour_balance {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (hk : qs.length = 38) :
    (byParity squareSum qs 0).length = 19 ∧ (byParity squareSum qs 1).length = 19 :=
  ⟨(balanced38 ok dom hk).1,(balanced38 ok dom hk).2.1⟩

end Queen75
