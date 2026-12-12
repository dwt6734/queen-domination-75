import Queen75.ThirdOdd
import Queen75.ThirdShape

/-!
# Part III. A missing column residue is impossible

The claim does not use the opposite-row progression. If the twenty
columns have ten entries in each nonzero residue modulo three, pair
one such class with each residue of the nineteen rows. The coefficient
bound for the 10 by 9 grid forces at least seventeen of the common
labels into one residue. This already contradicts the concentration
bound for the first colour.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI
open Queen75.Spacing (nr res)

def looseThree : List (List Int) :=
  [[-35,-23,-19,-11,-7,1,5,13,17,29],
   [-31,-23,-19,-11,-7,1,5,13,17,25],
   [-31,-19,-11,-7,1,5,13,17,25,37],
   [-23,-19,-11,-7,1,5,13,17,25,29]]

private theorem partition (l : List Int) : nr 0 l + nr 1 l + nr 2 l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with p|p|p <;>
      simp [nr,res,List.filter_cons,p] at ih ⊢ <;> omega

private theorem cut {xs ys k : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys k k) (j d s : Int) (di : (j-1)%3=d) (si : (j+1)%3=s)
    (lx : nr 1 xs=10) (sum : nr j k + nr d k + nr s k = 19) :
    nr j ys ≤ 10 ∧ (0 < nr j ys → nr j ys + nr j k ≤ 11) ∧
    (9 ≤ nr j ys → nr j k ≤ 1) := by
  have a : (res 1 xs).Nodup := nx.sublist List.filter_sublist
  have b : (res j ys).Nodup := ny.sublist List.filter_sublist
  have g : Cover (res 1 xs) (res j ys) (res d k) (res s k) := by
    intro x hx y hy
    obtain ⟨mx,px⟩ := List.mem_filter.mp hx
    obtain ⟨my,py⟩ := List.mem_filter.mp hy
    have := beq_iff_eq.mp px
    have := beq_iff_eq.mp py
    rcases c x mx y my with h|h
    · exact .inl (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
    · exact .inr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr (by omega)⟩)
  unfold nr at *
  by_cases h : (res j ys).length=0
  · omega
  obtain ⟨l,h9,_,h11,_⟩ := quota a b g (by omega) (by omega)
  have := h9 lx
  have := h11 lx
  omega

private theorem triple {y z t a b c : Nat}
    (size : y+z+t=19) (labels : a+b+c=19)
    (h : a≤16 ∧ b≤16 ∧ c≤16)
    (p : y≤10 ∧ (0<y → y+a≤11) ∧ (9≤y → a≤1))
    (r : z≤10 ∧ (0<z → z+b≤11) ∧ (9≤z → b≤1))
    (s : t≤10 ∧ (0<t → t+c≤11) ∧ (9≤t → c≤1)) : False := by
  obtain ⟨y1,y2,y3⟩ := p
  obtain ⟨z1,z2,z3⟩ := r
  obtain ⟨t1,t2,t3⟩ := s
  by_cases yp : 0<y
  · by_cases zp : 0<z
    · by_cases tp : 0<t
      · have := y2 yp
        have := z2 zp
        have := t2 tp
        omega
      · have := y3 (by omega)
        have := z3 (by omega)
        omega
    · have := y3 (by omega)
      have := t3 (by omega)
      omega
  · have := z3 (by omega)
    have := t3 (by omega)
    omega

variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem translate_nr (l : List Int) (q : Int) (p : q%3=q) :
    nr 0 (l.map (·-q))=nr q l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x%3=q
    · have h' : (x-q)%3=0 := by omega
      simp [nr,res,List.filter_cons,h,h'] at ih ⊢
      exact ih
    · have h' : (x-q)%3≠0 := by omega
      simp [nr,res,List.filter_cons,h,h'] at ih ⊢
      exact ih

theorem Start.no_ten_mod_three (b : Start qs i j a)
    (l : nr 1 (X qs i a)=10) : False := by
  have m (q : Int) (p : q%3=q) : nr q (H qs i j a)≤16 := by
    rw [← translate_nr _ q p]
    exact b.concentration q
  have nx : (X qs i a).Nodup := b.ax.nd
  have ny : (Y qs j).Nodup := shifted_nd _ _ _
  have cov : Cover (X qs i a) (Y qs j) (H qs i j a) (H qs i j a) := b.ax.cover _
  have k := (partition _).trans b.hl
  exact triple ((partition _).trans b.yl) k ⟨m 0 rfl,m 1 rfl,m 2 rfl⟩
    (cut nx ny cov 0 2 1 rfl rfl l (by omega))
    (cut nx ny cov 1 0 2 rfl rfl l (by omega))
    (cut nx ny cov 2 1 0 rfl rfl l (by omega))

theorem Start.reject_three (b : Start qs i j a) (_o : OddType qs i j a)
    {zs : List Int} (hz : zs ∈ looseThree) (px : (X qs i a).Perm (zs ++ zs.map Neg.neg)) :
    False := by
  apply b.no_ten_mod_three
  have p := (px.filter (fun t => t%3==1)).length_eq
  change nr 1 (X qs i a) = nr 1 (zs ++ zs.map Neg.neg) at p
  rw [p]
  simp only [looseThree,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> decide +kernel

end Queen75.Third
