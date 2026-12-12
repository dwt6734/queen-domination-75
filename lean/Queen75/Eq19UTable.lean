import Queen75.Eq19UPower
import Queen75.Eq19UModels
import Queen75.Eq19UShapes
import Queen75.UnequalDiscData

/-! A finite check on the integer roots. Every root compatible
with parity, the square sum and the elementary fourth-power bounds
gives a row in the moment table. Both signs of the sum are retained. -/
namespace Queen75.Unequal
open ZI

set_option maxHeartbeats 25000000
set_option maxRecDepth 18000
set_option Elab.async false

def reflect (ys : List Int) := (ys.map Neg.neg).reverse

def alt (m : Bool) (ys : List Int) := if m then ys else reflect ys

def modelTest (r u : List Int) (m : Bool) (h : Nat) (W : Int) : Bool :=
  let R := Even.sq r
  let A := minor2 m R W h
  let B := minor3 m R W h
  let C := minor4 m R W h
  !(r.all (fun z => (z+(h:Int))%2 == 1)) ||
    decide (A<0) || A%140 != 0 || decide (C<0) || decide (1470000*(9*37^4) < C) ||
    minorModels.any (fun p =>
      p.1 == h && 140*p.2.1 == A && 245*p.2.2.1 == B &&
      1470000*p.2.2.2.1 == C &&
      let ys := p.2.2.2.2
      (ys.isEmpty ||
        (shapes.contains (r,u,alt m ys,ys) &&
         shapes.contains (r,u,alt m (reflect ys),reflect ys))))

theorem checkedModels : smallCandidates.all (fun p =>
    modelTest p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) = true := by
  decide +kernel

theorem find_model {r u : List Int} {m : Bool} {h : Nat} {W a b c : Int}
    (mem : (r,u,m,h,W) ∈ smallCandidates)
    (par : ∀ z ∈ r, (z+(h:Int))%2=1)
    (ha : 140*a=minor2 m (Even.sq r) W h)
    (hb : 245*b=minor3 m (Even.sq r) W h)
    (hc : 1470000*c=minor4 m (Even.sq r) W h)
    (na : 0≤a) (bc : 0≤c ∧ c≤9*37^4) :
    ∃ ys, ((h:Int),a,b,c,ys) ∈ minorModels ∧
      (ys=[] ∨ ((r,u,alt m ys,ys) ∈ shapes ∧
        (r,u,alt m (reflect ys),reflect ys) ∈ shapes)) := by
  have ht := List.all_eq_true.mp checkedModels _ mem
  have p : r.all (fun z => (z+(h:Int))%2 == 1)=true :=
    List.all_eq_true.mpr fun z hz => beq_iff_eq.mpr (par z hz)
  have h₁ : decide (140*a<0) = false := decide_eq_false (by omega)
  have h₂ : 140*a%140 = 0 := by omega
  have h₃ : decide (1470000*c<0) = false := decide_eq_false (by omega)
  have h₄ : decide (1470000*(9*37^4)<1470000*c) = false := decide_eq_false (by omega)
  simp only [modelTest,p,← ha,← hb,← hc,h₁,h₂,h₃,h₄,bne_self_eq_false,
    Bool.not_true,Bool.false_or,List.any_eq_true] at ht
  obtain ⟨⟨t,k,j,l,ys⟩,hm,ok⟩ := ht
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,List.contains_iff_mem,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨e,f⟩,g⟩,i⟩,last⟩ := ok
  refine ⟨ys,?_,last⟩
  rwa [← e,show a=k by omega,show b=j by omega,show c=l by omega]

end Queen75.Unequal
