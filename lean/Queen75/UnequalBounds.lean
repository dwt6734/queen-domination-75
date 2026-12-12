import Queen75.UnequalTransport
import Queen75.Eq19UAxis
import Queen75.UnequalLabels
import Queen75.UnequalObstructions

/-! # Complementary residue classes and the final signed strips -/
namespace Queen75.Unequal
open Queen75.Four Queen75.Large

def Enough (ts : List Int) : Prop :=
  ∀ t : Int, t%2=1 → 8 ≤ (ts.filter (fun z => z%4 == t%4)).length

private theorem enough {ts : List Nat} {a i j : Nat} (ij : i+j=1)
    (par : a%2=i) (len : (Spacing.linesOf ts j).length=18)
    (lo : 8 ≤ (Four.piece (Spacing.linesOf ts j) (a+1)).length)
    (hi : (Four.piece (Spacing.linesOf ts j) (a+1)).length ≤ 10)
    {p : Int} (pi : p%2=i) : Enough (sub (axis (Spacing.linesOf ts j)) p) := by
  intro t ht
  have eq (b : Nat) (e : (b:Int)%4=(t+p)%4) :
      ((sub (axis (Spacing.linesOf ts j)) p).filter (fun z => z%4 == t%4)).length =
        (Four.piece (Spacing.linesOf ts j) b).length := by
    simp only [sub,axis,List.filter_map,List.length_map,Four.piece]
    congr 1
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,beq_iff_eq]
    omega
  by_cases h : (↑(a+1:Nat):Int)%4=(t+p)%4
  · rw [eq _ h]; exact lo
  · have m := piece_total (a:=a+1) (by omega) (lines_parity ts j)
    rw [eq (a+1+2) (by omega)]
    omega


variable {qs : List Cell} {i j a b : Nat}

theorem sides (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (lab : Four.Unequal qs a b) {p q : Int} (pi : p%2=i) (qj : q%2=j) :
    Enough (sub (axis (cols qs j)) p) ∧ Enough (sub (axis (rows qs i)) q) := by
  obtain ⟨hx,hy⟩ := sp.smaller sel lab
  obtain ⟨_,l,k,t,u,_⟩ := sp.refine sel lab
  have := sel.opposite
  exact ⟨enough (ts:=qs.map Prod.fst) sel.opposite sp.ax hx l k pi,
         enough (ts:=qs.map Prod.snd) (by omega) sp.by' hy t u qj⟩

theorem strips (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (lab : Four.Unequal qs a b) (cap : ∀ p q : Int, Spacing.score qs 1 p q ≤ 33) :
    ∃ p q flip r u d s e k c, Placed qs i j p q flip r u d s ∧ Pattern r u d s e k c ∧
      (d.filter (fun z => z%2 == 1)).length=10 ∧ (s.filter (fun z => z%2 == 1)).length=8 := by
  obtain ⟨p,q,t,r,u,x,y,d,s,f,g,w,b,od,os⟩ := realized sel sp lab
  rcases b.labels b.axes with h|h|⟨e,k,c,h⟩
  · exact (w.not_short sel h).elim
  · exact (w.not_three (cap p q) h).elim
  · exact ⟨p,q,t,_,_,_,_,e,k,c,w,h,od,os⟩

end Queen75.Unequal
