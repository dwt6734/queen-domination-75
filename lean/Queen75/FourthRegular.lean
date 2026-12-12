import Queen75.FourthEndpoints
import Queen75.FourthThree

namespace Queen75.Large
open Queen75.Four
open Queen75.Radii (signs)

namespace Paired

def reg := (dense.drop 2).take 16

theorem in_reg {ws vs : List Nat} (m : (ws,vs,[4,8,12,16]) ∈ dense)
    (h : ¬ Compact ws vs ∧ ¬(ws=[20,24,28,32,36] ∧ vs=[22,26,30,34,38])) :
    (ws,vs,[4,8,12,16]) ∈ reg := by
  have part : dense =
      ([2,6,10,14,18],[4,8,12,16,20],[4,8,12,16]) ::
      ([4,8,12,16,20],[2,6,10,14,18],[4,8,12,16]) ::
      (reg ++ [([20,24,28,32,36],[22,26,30,34,38],[4,8,12,16])]) := by decide +kernel
  rw [part,List.mem_cons,List.mem_cons,List.mem_append,List.mem_singleton] at m
  rcases m with e|e|m|e
  · cases e; exact (h.1 (.inl ⟨rfl,rfl⟩)).elim
  · cases e; exact (h.1 (.inr ⟨rfl,rfl⟩)).elim
  · exact m
  · cases e; exact (h.2 ⟨rfl,rfl⟩).elim

end Paired

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Ten.regular (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.reg ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs vs) ∧
      (sub (F qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs ws) := by
  obtain ⟨ws,vs,row,r,u,l,x,y⟩ := h.dense sel sp cap
  exact ⟨ws,vs,Paired.in_reg row (Paired.regular_ten sel sp h r u l x y),r,u,l,x,y⟩

theorem Nine.regular (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    ∃ ws vs, (ws,vs,[4,8,12,16]) ∈ Paired.reg ∧
      (sub (R qs i a) p).Perm (signs ws) ∧ (sub (U qs j b) q).Perm (signs ws) ∧
      (sub (D qs a b) (q-p)).Perm (0 :: signs [4,8,12,16]) ∧
      Missing (sub (X qs i a) p) (signs vs) ∧ Missing (sub (Y qs j b) q) (signs vs) := by
  obtain ⟨ws,vs,row,r,u,l,x,y⟩ := h.dense sel sp cap
  exact ⟨ws,vs,Paired.in_reg row (Paired.regular_nine sel sp h r u l x y),r,u,l,x,y⟩

end Queen75.Large
