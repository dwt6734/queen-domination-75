import Queen75.UnequalRestrictedCheck
import Queen75.UnequalShift
import Queen75.UnequalShiftParity

/-! # The restricted endpoint alternatives for the unequal split -/
namespace Queen75.Unequal
open Queen75.Large Queen75.Four Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {qs : List Cell} {i j : Nat} {p q e k c : Int} {f : Bool} {r u d s : List Int}
namespace Shift
variable {t : Bool} {a m n L x y : Int} {D S : List Int}

private theorem limit (h : Core t a L x y d s) (hd : d ⊆ D) (hs : s ⊆ S)
    (res : (∀ z ∈ D, z%4=0) ∧ (t=true → ∃ z ∈ S, z%4=2)) : Outer.Limited a L x y D S := by
  unfold Outer.Limited
  rcases h with ⟨p,u,v⟩|⟨p,e,g,k,v⟩
  · rw [if_pos p]; exact ⟨hs u,hs v,res.1⟩
  · rw [if_neg (by omega)]; exact ⟨hd g,hd k,hs v,res.2 e⟩

theorem Acquired.upgrade (h : Acquired f t a m n d s) (hd : d ⊆ D) (hs : s ⊆ S)
    (res : if f then (∀ z ∈ D, z%4=0) ∧ (t=true → ∃ z ∈ S, z%4=2)
                 else (∀ z ∈ S, z%4=0) ∧ (t=true → ∃ z ∈ D, z%4=2)) :
    Outer.Restricted a m n D S := by
  rcases h with h|h|h|h|h|h|h|h
  all_goals rw [h.1] at res
  · left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hd hs res⟩
  · right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hd hs res⟩
  · right; right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hd hs res⟩
  · right; right; right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hd hs res⟩
  · right; right; right; right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hs hd res⟩
  · right; right; right; right; right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hs hd res⟩
  · right; right; right; right; right; right; left; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hs hd res⟩
  · right; right; right; right; right; right; right; exact ⟨h.2.1,h.2.2.1,limit h.2.2.2 hs hd res⟩

end Shift

theorem Placed.restricted (w : Placed qs i j p q f r u d s) (sel : SelectedGrid qs i j)
    (h : Pattern r u d s e k c)
    (od : (d.filter (fun z => z%2 == 1)).length=10)
    (os : (s.filter (fun z => z%2 == 1)).length=8) :
    ∃ (P Q : Int) (A : Nat) (m n d₁ d₂ s₁ s₂ : Int),
      (A ∈ bandEnds ∧ P%2=i ∧ Q%2=j ∨
       A ∈ [23,25,27,29,31,33,35,37] ∧ P%2=j ∧ Q%2=i) ∧
      (Z A).Perm (m :: sub (axis (Four.cols qs i)) P) ∧
      (Z A).Perm (n :: sub (axis (Four.rows qs j)) Q) ∧
      (diffAll qs P Q).Perm (kernelLabels ++ [d₁,d₂]) ∧
      (sumAll qs P Q).Perm (kernelLabels ++ [s₁,s₂]) ∧
      Outer.Restricted A m n [d₁,d₂] [s₁,s₂] := by
  let t := decide (8 ∉ orient e d)
  have miss : t = true ↔ 8 ∉ orient e d := by simp [t]
  have ok := certified f t h.sign (w.k_ge sel h) (w.k_le sel h) h.endpoint
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ad,px⟩,py⟩,kd⟩,ks⟩,_⟩ := ok
  obtain ⟨ax,ay⟩ := Shift.axes w h t
  obtain ⟨ld,ls⟩ := Shift.labels w h miss
  have cd : kernelLabels ⊆ dt f t e c :=
    fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp kd z hz)
  have cs : kernelLabels ⊆ st f t e c :=
    fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp ks z hz)
  obtain ⟨d₁,d₂,pd,fd⟩ := Shift.extra
    (by simp only [diffAll,sub,List.length_map]; exact (colour_sizes sel).2) cd ld
  obtain ⟨s₁,s₂,ps,fs⟩ := Shift.extra
    (by simp only [sumAll,sub,List.length_map]; exact (colour_sizes sel).2) cs ls
  have ac := Shift.acquired f t h.sign (w.k_ge sel h) (w.k_le sel h) h.endpoint
  have rr := w.residue (t:=t) h.sign od os pd ps
  exact ⟨p+dx f t e,q+dy t e,radius t k c,xm f t e k c,ym t e k c,d₁,d₂,s₁,s₂,
    location (t:=t) f h.sign w.pi w.qj sel.opposite ad,
    (perm_ok px).trans (.cons _ ax),(perm_ok py).trans (.cons _ ay),
    pd,ps,ac.upgrade fd fs rr⟩

end Queen75.Unequal
