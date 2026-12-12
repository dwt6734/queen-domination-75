import Queen75.FourthRegular

/-!
# The common vacancy progression in both equal-count cases

The same endpoint A works for the two complete 19-line vacancy lists.
The offsets are in the original board units, without division by four.
The two missing values may be different.
-/
namespace Queen75.Large
open Queen75.Four Queen75.Imbalance
open Queen75.Radii (signs)

def endpoints : List Nat := [22,24,26,28,30,32,34,36]

def Z (A : Nat) : List Int :=
  signs [A-18,A-16,A-14,A-12,A-10,A-8,A-6,A-4,A-2,A]

def Vacancies (qs : List Cell) (i j : Nat) (p q : Int) (A : Nat) : Prop :=
  Missing (sub (axis (cols qs i)) p) (Z A) ∧
  Missing (sub (axis (rows qs j)) q) (Z A)

namespace Paired
def endpoint (w v : List Nat) := (w ++ v).foldl max 0

private def test (r : Triple) : Bool :=
  let a := endpoint r.1 r.2.1
  let u := signs r.1 ++ signs r.2.1
  decide (a ∈ endpoints ∧ (Z a).Nodup ∧ (Z a).length = u.length ∧ ∀ x ∈ Z a, x ∈ u)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem pass : reg.all test = true := by decide +kernel

theorem progression {ws vs : List Nat} (m : (ws,vs,[4,8,12,16]) ∈ reg) :
    endpoint ws vs ∈ endpoints ∧ (Z (endpoint ws vs)).Perm (signs ws ++ signs vs) := by
  have h := List.all_eq_true.mp pass _ m
  unfold test at h
  dsimp only at h
  obtain ⟨e,nd,len,sub⟩ := of_decide_eq_true h
  exact ⟨e, perm_of_subset nd (fun x hx => sub x hx) len⟩

theorem combine {ts : List Nat} {i a : Nat} {p : Int} {w v z : List Int}
    (ha : a%2=i)
    (large : (sub (axis (piece (Spacing.linesOf ts i) a)) p).Perm w)
    (minor : Missing (sub (axis (piece (Spacing.linesOf ts i) (a+2))) p) v)
    (split : z.Perm (w ++ v)) :
    Missing (sub (axis (Spacing.linesOf ts i)) p) z := by
  have eq : (Spacing.linesOf ts i).filter (fun x => !(x%4 == a%4)) =
      piece (Spacing.linesOf ts i) (a+2) := by
    apply List.filter_congr
    intro x hx
    have := lines_parity _ _ _ hx
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have t := List.filter_append_perm (fun x => x%4 == a%4) (Spacing.linesOf ts i)
  rw [eq] at t
  have halves := (t.map (fun n : Nat => (n:Int))).map (fun x : Int => x-p)
  simp only [List.map_append] at halves
  obtain ⟨x,px⟩ := minor
  refine ⟨x,?_⟩
  exact split.trans ((large.symm.append px).trans
    (List.perm_append_comm.trans (.cons x (List.perm_append_comm.trans halves))))

end Paired

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

theorem Nine.shape (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Nine qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    ∃ A ∈ endpoints, Vacancies qs i j p q A := by
  obtain ⟨ws,vs,m,r,u,_,x,y⟩ := h.regular sel sp cap
  obtain ⟨e,t⟩ := Paired.progression m
  exact ⟨_,e,Paired.combine sp.ax r x t,Paired.combine sp.by' u y t⟩

theorem Ten.shape (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (h : Ten qs i j a b p q) (cap : Spacing.score qs 1 p q ≤ 33) :
    ∃ A ∈ endpoints, Vacancies qs i j p q A := by
  obtain ⟨ws,vs,m,r,u,_,x,y⟩ := h.regular sel sp cap
  obtain ⟨e,t⟩ := Paired.progression m
  exact ⟨_,e,Paired.combine sp.ax r x t,
    Paired.combine sp.by' u y (t.trans List.perm_append_comm)⟩

end Queen75.Large
