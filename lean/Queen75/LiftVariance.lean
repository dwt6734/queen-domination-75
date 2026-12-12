import Queen75.LiftGrid

/-!
# Two translated rows of length nineteen

Translate each row class and its labels by the same offset. The two
classes then lack one element each from the same centred set of twenty.
Subtracting the common translation from the energy leaves a nonnegative
quadratic error in the repeated row and the sum of the offsets.
-/
namespace Queen75.Lift
open Queen75.Even (sq perm_sum)

private theorem restore {xs ys : List Int} {a : Int}
    (l : xs.length=19) (p : (xs.map (·-a)).Perm ys) :
    xs.sum = ys.sum + 19*a ∧ sq xs = sq ys + 2*(a*ys.sum) + 19*(a*a) := by
  have pm := p.map (·+a)
  simp only [List.map_map,Function.comp_def,Int.sub_add_cancel] at pm
  change (xs.map id).Perm _ at pm
  rw [List.map_id] at pm
  have ly := p.length_eq.symm
  rw [List.length_map,l] at ly
  obtain ⟨s,e⟩ := Full.sq_translation ys a
  rw [ly] at s e
  exact ⟨(perm_sum pm).trans s,(perm_sum (pm.map _)).trans e⟩

private theorem pair {Z Y H hs : List Int} {q h : Int}
    (s : Z.sum=0) (ly : Y.length=19) (lh : H.length=19)
    (y : Z.Perm (h :: Y.map (·-q))) (a : (H.map (·-q)).Perm hs) :
    Y.sum + H.sum = (hs.sum-h) + 38*q ∧
    sq Y + sq H = sq Z + sq hs - h*h + 2*(q*(hs.sum-h)) + 38*(q*q) := by
  have sy := perm_sum y
  rw [s,List.sum_cons] at sy
  have ey : sq Z = h*h + sq (Y.map (·-q)) := perm_sum (y.map _)
  obtain ⟨uy,vy⟩ := restore (a:=q) ly (.refl _)
  obtain ⟨uh,vh⟩ := restore lh a
  rw [show (Y.map (·-q)).sum = -h by omega,Int.mul_neg] at vy
  rw [Int.mul_sub q]
  omega

private theorem quadratic (r s : Int) :
    0 ≤ r*r - s*r + 19*(s*s) := by
  have nn (a : Int) : 0 ≤ a*a := by rw [← Int.natAbs_mul_self]; omega
  have e := nn (r-s)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm r s] at e
  have := nn s
  have := nn r
  omega

private theorem relative (p q a b r : Int) (m : a+b+38*(p+q)=r) :
    2*(q*a) + 38*(q*q) + 2*(p*b) + 38*(p*p) ≤
      r*r + 19*(p-q)*(p-q) + (p-q)*(b-a) := by
  have e := quadratic r (p+q)
  have u : (p+q)*(a+b) + 19*((p+q)*(p+q)) ≤ r*r := by
    rw [show a+b = r-38*(p+q) by omega,Int.mul_sub,Int.mul_left_comm (p+q) 38]
    omega
  rw [Int.mul_assoc 19]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm q p] at u ⊢
  omega

theorem Grid.variance {Z W Y R H J : List Int} (g : Grid Z W Y R H J)
    {h k q p : Int} {hs js : List Int}
    (y : Z.Perm (h :: Y.map (·-q))) (r : Z.Perm (k :: R.map (·-p)))
    (a : (H.map (·-q)).Perm hs) (b : (J.map (·-p)).Perm js) :
    70300 ≤ 3*sq Z + sq W + sq hs + sq js - h*h - k*k +
      19*(p-q)*(p-q) + (p-q)*((js.sum-k)-(hs.sum-h)) := by
  obtain ⟨s,tot,en,_⟩ := g.energy
  obtain ⟨s1,e1⟩ := pair g.sumZ g.ly g.lh y a
  obtain ⟨s2,e2⟩ := pair g.sumZ g.lr g.lj r b
  have := relative p q (hs.sum-h) (js.sum-k) s (by omega)
  omega

end Queen75.Lift
