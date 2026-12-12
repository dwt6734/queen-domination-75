import Queen75.ABase

namespace Queen75.Even

def ref (J : Int) := (List.range (J+1).toNat).map (fun (i : Nat) => 2*(i:Int)-J)
def cost (J : Int) := sq (ref J)
def Inside (J : Int) (l : List Int) : Prop :=
  ∀ z : Int, z%2 = J%2 → -J+2 ≤ z → z ≤ J-2 → z ∈ l
def Rim (J m : Int) := m = J ∨ m = -J
def Edge (J m : Int) := Rim J m ∨ Rim (J+2) m
def Level (J : Int) (l : List Int) := J ∈ l ∧ -J ∈ l

structure Laws : Prop where
  holes {J e f m n : Int} {l r : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hc : Meet J e f l r) (hi : Inside (35-J) r) (hm : Rim J m) (hn : m ∉ l)
      (hs : (r.length:Int) = (35-J)+1+n) (hk : n=0 ∨ n=1) :
      ∃ w, Edge (35-J) w ∧ w ∉ r ∧ (m-e = w-f ∨ m-e = -(w-f)) ∧
        ((n=1 ∧ r.sum = -w) ∨
        ∃ u, Edge (35-J) u ∧ u ∉ r ∧ u ≠ w ∧ u+w=2*f ∧
          (n=0 → r.sum = -2*f) ∧
          (n=1 → sq r + u*u + w*w =
            cost (35-J) + 2*((37-J)*(37-J)) + (r.sum+2*f)*(r.sum+2*f)))
  unique {J e f m : Int} {l r : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hc : Meet J e f l r) (hr : (r.length:Int) ≤ 37-J)
      (he : 0 < e) (hm : Rim J m) (hn : m ∉ l) : -m ∈ l
  exactCore {J : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hs : Side J l) (hi : Inside J l) (h : Level J l) :
      l.sum=0 ∧ sq l = cost J ∧ J+2 ∉ l ∧ -(J+2) ∉ l
  exactExtra {J e : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hs : Side J l) (hi : Inside J (e::l)) (h : Level J (e::l)) :
      let y := e+l.sum
      sq l + e*e = cost J + y*y ∧
      (y≠e → -J ≤ e ∧ e ≤ J ∧ -36 ≤ y ∧ y ≤ 36) ∧
      (J+2 ∈ e::l → y=J+2) ∧ (-(J+2) ∈ e::l → y=-(J+2))
  single {J m : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hs : Side J l) (hi : Inside J l) (hm : Rim J m) (hn : m ∉ l) (hp : -m ∈ l) :
      l.sum ≠ 0 ∧ -36 ≤ m+l.sum ∧ m+l.sum ≤ 36 ∧
      sq l + m*m = cost J + (m+l.sum)*(m+l.sum) ∧ sq l ≤ cost J + 1296
  double {J m e a : Int} {l : List Int} (hj : 3 ≤ J) (hj' : J ≤ 32)
      (hs : Side J l) (hi : Inside J (e::l)) (hm : Rim J m) (hn : m ∉ e::l)
      (hp : -m ∈ e::l) (ha : 1 ≤ a) (ha' : a ≤ 19) :
      sq l ≤ cost J + 2592 ∧ (l.sum=0 → sq l - cost J ≠ gap a)

structure Shape (L e f : Int) (x y t v : List Int) : Prop
    extends Reduced L e f x y t v, Laws where
  low : 4 ≤ L
  high : L ≤ 32
  ix : Inside L x
  iy : Inside (35-L) y
  it : Inside (35-L) (e::t)
  iv : Inside L (f::v)
  eqcost : cost L + cost (35-L) = referenceEnergy (L/2+1)

theorem Meet.swap {J e f : Int} {l r : List Int} (h : Meet J e f l r) :
    Meet (35-J) f e r l := by
  intro w z hw hz hlen hwr hzl
  have := h z w (by omega) (by omega) (by omega) hzl hwr
  omega

theorem not_level {J : Int} {l : List Int} (h : ¬ Level J l) :
    ∃ m, Rim J m ∧ m ∉ l := by
  by_cases hJ : J ∈ l
  · exact ⟨-J,.inr rfl,fun hh => h ⟨hJ,hh⟩⟩
  · exact ⟨J,.inl rfl,hJ⟩
end Queen75.Even
