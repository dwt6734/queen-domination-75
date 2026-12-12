import Queen75.FourthLPResult

/-!
# Lower bounds for the four exceptional signed labels

The sign of the omitted row determines the long label. Which of the
four row endpoints is omitted also decides the short label. Opposite
omissions interchange the two directions. A free slot need only meet
its own charge floor and may repeat a prescribed entry.
-/
namespace Queen75.FourthLP
open Queen75.Large

private def threeCosts (L u v : Int) (d s : Int → Int) (Ld Ls K : Int) : Bool :=
  decide (K ≤ 2*Ld + s u + s v) &&
  decide (K ≤ d 18 + d (-18) + s u + Ls) &&
  decide (K ≤ d L + d (-L) + s v + Ls)

def good (A : Nat) (m n : Int) (d s : Int → Int) (Ld Ls K : Int) : Bool :=
  let L := 2*(A:Int)-18
  let u : Int := if n=(A:Int) ∨ n= -((A:Int)-18) then -18 else 18
  let v := if n>0 then -L else L
  if m=n then threeCosts L u v d s Ld Ls K
  else threeCosts L u v s d Ls Ld K

private theorem pairCost {a b x y : Int} (f : Int → Int)
    (h : a ≠ b) (ha : a ∈ [x,y]) (hb : b ∈ [x,y]) :
    f x + f y = f a + f b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with hb|hb
  · exact (h hb.symm).elim
  · rw [hb]
  · rw [hb,Int.add_comm]
  · exact (h hb.symm).elim

private theorem oneCost {a x y M : Int} {f : Int → Int}
    (ha : a ∈ [x,y]) (hx : M ≤ f x) (hy : M ≤ f y) :
    f a + M ≤ f x + f y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha|ha <;> rw [ha] <;> omega

private theorem orientedBound {L u v e f g h : Int}
    {d s : Int → Int} {Ld Ls K : Int} (hl : 18 < L) (hu : u ≠ v)
    (sp : Outer.ABC L u v [e,f] [g,h])
    (de : Ld ≤ d e) (df : Ld ≤ d f) (sg : Ls ≤ s g) (sh : Ls ≤ s h)
    (ck : threeCosts L u v d s Ld Ls K = true) :
    K ≤ d e + d f + s g + s h := by
  simp only [threeCosts,Bool.and_eq_true,decide_eq_true_eq] at ck
  rcases sp with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have := pairCost s hu a b
    omega
  · have := pairCost d (by decide : (18:Int) ≠ -18) a b
    have := oneCost c sg sh
    omega
  · have := pairCost d (show L ≠ -L by omega) a b
    have := oneCost c sg sh
    omega

set_option maxHeartbeats 600000 in
theorem bound {A : Nat} {m n e f g h : Int}
    {d s : Int → Int} {Ld Ls K : Int}
    (ha : A ∈ bandEnds) (sp : Outer.Special (A:Int) m n [e,f] [g,h])
    (de : Ld ≤ d e) (df : Ld ≤ d f) (sg : Ls ≤ s g) (sh : Ls ≤ s h)
    (ck : good A m n d s Ld Ls K = true) :
    K ≤ d e + d f + s g + s h := by
  have hl : 18 < 2*(A:Int)-18 := by
    simp only [bandEnds,List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  clear ha
  unfold good at ck
  rcases sp with ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ |
    ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩
  all_goals
    dsimp only at ck
    split at ck <;> try omega
    all_goals split at ck <;> try omega
    all_goals split at ck <;> try omega
  all_goals
    first
    | exact orientedBound hl (by omega) t de df sg sh ck
    | have := orientedBound hl (by omega) t sg sh de df ck
      omega

end Queen75.FourthLP
