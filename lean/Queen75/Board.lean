import Std

/-!
A placement is a list of pairs of natural numbers. On a board of order n the
two coordinates run from 0 through n-1. In the paper they are translated by
-37. Equality of differences is written without truncated subtraction.
-/
namespace Queen75
abbrev Cell := Nat × Nat

def OnBoard (n : Nat) (p : Cell) : Prop := p.1 < n ∧ p.2 < n

def Attacks (q p : Cell) : Prop :=
  q.1 = p.1 ∨ q.2 = p.2 ∨ q.1 + p.2 = p.1 + q.2 ∨ q.1 + q.2 = p.1 + p.2

def Covers (qs : List Cell) (p : Cell) : Prop := ∃ q ∈ qs, Attacks q p

def Dominates (n : Nat) (qs : List Cell) : Prop :=
  ∀ p : Cell, OnBoard n p → Covers qs p

def Legal (n : Nat) (qs : List Cell) : Prop :=
  qs.Nodup ∧ ∀ q ∈ qs, OnBoard n q

def HasCover (n k : Nat) : Prop :=
  ∃ qs : List Cell, Legal n qs ∧ qs.length = k ∧ Dominates n qs

def hits (qs : List Cell) (x y : Nat) : Bool :=
  qs.any fun q => q.1 == x || q.2 == y || q.1 + y == x + q.2 || q.1 + q.2 == x + y

theorem hits_iff (qs : List Cell) (x y : Nat) :
    hits qs x y = true ↔ Covers qs (x,y) := by
  simp only [hits, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Covers, Attacks, or_assoc]

theorem empty_lines (n : Nat) (qs : List Cell) (h : Dominates n qs)
    (x y : Nat) (hx : x < n) (hy : y < n)
    (cx : x ∉ qs.map Prod.fst) (ry : y ∉ qs.map Prod.snd) :
    ∃ q ∈ qs, q.1 + y = x + q.2 ∨ q.1 + q.2 = x + y := by
  obtain ⟨q, hq, hc⟩ := h (x,y) ⟨hx,hy⟩
  refine ⟨q, hq, ?_⟩
  rcases hc with h1 | h2 | h3
  · exact False.elim (cx (List.mem_map.mpr ⟨q,hq,h1⟩))
  · exact False.elim (ry (List.mem_map.mpr ⟨q,hq,h2⟩))
  · exact h3

theorem same_colour (x y u v : Nat)
    (h : u+y = x+v ∨ u+v = x+y) : (x+y)%2 = (u+v)%2 := by omega
end Queen75
