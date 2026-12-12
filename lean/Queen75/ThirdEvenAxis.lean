import Queen75.ThirdEvenSupports

/-!
# Common hypotheses for the two centred band arguments

The charge argument uses the two complementary parity classes. It
does not require a particular choice of which class is even.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.Radii

structure Tableau (qs : List Cell) (i j : Nat) (a q h A : Int) (m : Nat) : Prop where
  b : Start qs i j a
  p : q%2=1-((i:Int)-(37+a))%2
  radius : 21 ≤ A ∧ A ≤ 37
  bound : 76-A ≤ (m:Int)
  a_bound : A-37 ≤ a ∧ a ≤ 37-A
  q_bound : A-39 ≤ q+j ∧ q+j ≤ 39-A
  py : (X qs i a).Perm (h :: (Y qs j).map (·-q))
  square : (X qs i a).Perm (signs (radii A.toNat))
  hb : core ⊆ Hb qs i j a q ∧ (Hb qs i j a q).Nodup ∧ (Hb qs i j a q).length=19 ∧
      ∀ z ∈ Hb qs i j a q, z%2=0 ∧ InFrame A z

variable {qs : List Cell} {i j m : Nat} {a q h A : Int}

theorem Band.tableau (d : Band qs i j a q h A) : Tableau qs i j a q h A 48 := by
  have := d.radius
  have := d.ev.1
  have := d.p
  exact ⟨d.b,by omega,by omega,by omega,d.a_bound,⟨d.q_bound.1,d.q_bound.2.1⟩,d.py,d.square,d.hb⟩

theorem Tableau.r_len (d : Tableau qs i j a q h A m) : (Rb qs j q).length=18 := by
  rw [Rb,coords,List.length_map]
  exact d.b.r18

theorem Tableau.parity (d : Tableau qs i j a q h A m)
    (r : Int) (hr : r ∈ Rb qs j q) : r%2=1-((i:Int)-(37+a))%2 := by
  have := d.p
  have := d.b.rj
  have := shifted_range hr
  omega

def testBound (c : Trial) (a m : Nat) : Bool :=
  (List.range (2*m+1)).all (fun l => decide (c.v l ≤ c.bv l)) &&
  (List.range (m+1)).all fun y =>
    (List.range (y+1)).all fun x =>
      ((radii a).contains x && (radii a).contains y) ||
      ((x%2 == y%2 || decide (c.bv (y-x) + c.bv (y+x) ≤ c.f x + c.f y)) &&
       (!lab a (y-x) || !lab a (y+x) || decide (c.u (y-x) + c.u (y+x) ≤ c.f x + c.f y)))

end Queen75.Third
