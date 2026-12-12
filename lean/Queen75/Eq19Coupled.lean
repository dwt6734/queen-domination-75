import Queen75.Eq19Moment

/-! # Relating the two colour grids across a change of origin -/
namespace Queen75.Eq19
open Spacing ZI Even

def xAxis (qs : List Cell) (i : Nat) (p : Int) := whole (qs.map Prod.fst) i p
def yAxis (qs : List Cell) (j : Nat) (q : Int) := whole (qs.map Prod.snd) j q

theorem whole_length (ts : List Nat) (i : Nat) (p : Int) :
    (whole ts i p).length = (linesOf ts i).length := by
  simp [whole,Large.sub,Large.axis]

theorem whole_nd (ts : List Nat) (i : Nat) (p : Int) : (whole ts i p).Nodup :=
  Large.sub_nd (Large.axis_nd (Four.lines_nodup _ _)) _

theorem whole_parity {ts : List Nat} {i : Nat} {p z : Int} (h : z ∈ whole ts i p) :
    (z+p)%2 = i := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp (Large.mem_sub.mp h)
  have := Four.lines_parity ts i u hu
  change (u:Int) = z+p at e
  omega

private theorem shifted (xs : List Int) (t : Int) :
    (xs.map (fun z => z+t)).sum = xs.sum + xs.length*t ∧
    sq (xs.map (fun z => z+t)) = sq xs + 2*t*xs.sum + xs.length*t^2 := by
  induction xs with
  | nil => simp [sq]
  | cons z xs ih =>
    unfold sq at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,
      ih.1,ih.2]
    constructor <;> int_ring

theorem whole_shift (ts : List Nat) (i : Nat) (p r : Int) :
    whole ts i p = (whole ts i r).map (fun z => z+(r-p)) := by
  simp only [whole,Large.sub,List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  omega

variable {qs : List Cell} {i j k : Nat} {p r q d e f : Int}

theorem Board.energy (h : Board qs) (hi : i ≤ 1) (hj : j ≤ 1) (hk : (i+j)%2=(k+1)%2)
    (p q : Int) :
    let xs := xAxis qs i p
    let ys := yAxis qs j q
    let D := (diff qs k p q).sum
    let S := (plus qs k p q).sum
    19 * (sq xs + xs.sum^2 - sq ys - ys.sum^2) +
      20 * ((xs.sum+ys.sum)*D - (xs.sum-ys.sum)*S - D*S) = 0 := by
  have grid := h.grid i j
  rw [hk] at grid
  have cov := Imbalance.translate_grid grid p q
  have c : Cover (xAxis qs i p) (yAxis qs j q) (diff qs k p q) (plus qs k p q) := by
    simpa only [xAxis,yAxis,whole,Large.sub,Large.axis,List.map_map,Function.comp_def,
      diff,plus,tint,Four.cols,Four.rows,shift] using cov
  have len : (tint qs k).length = 19 := h.size ((k+1)%2) (by omega)
  apply Eq19.energy (whole_nd ..) (whole_nd ..) c
  · exact (whole_length ..).trans (h.x i hi)
  · exact (whole_length ..).trans (h.y j hj)
  · simp [diff,Spacing.D,len]
  · simp [plus,Spacing.S,len]

/-- The common completed list has a fixed square sum. It drops out
of the first interpolation constraint in each of the two grids. -/
theorem Board.factor (h : Board qs) (hi : i ≤ 1)
    (m : Match (xAxis qs i p) (yAxis qs 1 q) d e) :
    let D := (diff qs i p q).sum
    let S := (plus qs i p q).sum
    (D + e - d) * (S + e + d) = e^2 - d^2 := by
  have z := h.energy hi (show 1≤1 by decide) (k:=i) rfl p q
  dsimp only at z ⊢
  rw [m.sums.1,m.sums.2] at z
  have u : sq (xAxis qs i p) + (-d)^2 - sq (yAxis qs 1 q) - (-e)^2 = 0 := by
    rw [show (-d)^2 = d^2 by int_ring,show (-e)^2 = e^2 by int_ring]
    have := m.energy
    omega
  rw [u] at z
  apply Int.eq_of_mul_eq_mul_left (show (20:Int) ≠ 0 by decide)
  calc
    _ = 20*(e^2-d^2) - (19 * 0 + 20 * ((-d + -e)*(diff qs i p q).sum -
      (-d - -e)*(plus qs i p q).sum - (diff qs i p q).sum*(plus qs i p q).sum)) := by int_ring
    _ = _ := by rw [z,Int.sub_zero]


theorem Match.shifted_energy (h : Board qs) (hi : i ≤ 1)
    (m : Match (xAxis qs i r) (yAxis qs 1 q) d e) (p : Int) :
    (xAxis qs i p).sum = 19*(r-p)-d ∧
    sq (xAxis qs i p) + (xAxis qs i p).sum^2 =
      sq (yAxis qs 1 q) + e^2 - 40*(r-p)*d + 380*(r-p)^2 := by
  have len : (xAxis qs i r).length = 19 := (whole_length ..).trans (h.x i hi)
  have eq : xAxis qs i p = (xAxis qs i r).map (fun z => z+(r-p)) := whole_shift _ _ _ _
  obtain ⟨sm,sc⟩ := shifted (xAxis qs i r) (r-p)
  rw [eq,sm,sc,m.sums.1,len,← m.energy]
  change -d + 19*(r-p) = _ ∧ sq _ + 2*(r-p)* -d + 19*(r-p)^2 + (-d + 19*(r-p))^2 = _
  constructor <;> int_ring

set_option maxHeartbeats 4000000
private theorem combine (M Z z t a b e d s D S : Int)
    (first : (d+e-a)*(s+e+a) = e^2-a^2)
    (second : (D+e-b)*(S+e+b) = e^2-b^2)
    (x : 19 * (M - 40*t*b + 380*t^2 - Z - z^2) +
      20 * ((19*t-b+z)*d - (19*t-b-z)*s - d*s) = 0)
    (y : 19 * (M - 40*(-t)*a + 380*(-t)^2 - Z - z^2) +
      20 * ((19*(-t)-a+z)*D - (19*(-t)-a-z)*S - D*S) = 0) :
    (19*t+a-b)*(d-s+D-S)+(z+e)*(d+s-D-S) = 38*t*(a+b) := by
  apply Int.eq_of_mul_eq_mul_left (show (20:Int) ≠ 0 by decide)
  apply Int.sub_eq_zero.mp
  calc
    _ = (19 * (M - 40*t*b + 380*t^2 - Z - z^2) +
      20 * ((19*t-b+z)*d - (19*t-b-z)*s - d*s)) -
      (19 * (M - 40*(-t)*a + 380*(-t)^2 - Z - z^2) +
      20 * ((19*(-t)-a+z)*D - (19*(-t)-a-z)*S - D*S)) +
      20*((d+e-a)*(s+e+a) - (e^2-a^2)) - 20*((D+e-b)*(S+e+b) - (e^2-b^2)) := by int_ring
    _ = _ := by rw [x,y,first,second]; simp

variable {p₀ p₁ d₀ d₁ : Int}

/-- Four simultaneous second-order tests. No moment of degree two
remains in this relation, even for the uncompleted fourth axis. -/
theorem Common.coupled (h : Board qs) (m : Common qs p₀ p₁ q d₀ d₁ e) :
    let t := p₁-p₀
    let z := (yAxis qs 0 q).sum
    let d := (diff qs 0 p₀ q).sum
    let s := (plus qs 0 p₀ q).sum
    let D := (diff qs 1 p₁ q).sum
    let S := (plus qs 1 p₁ q).sum
    (19*t+d₀-d₁)*(d-s+D-S)+(z+e)*(d+s-D-S) = 38*t*(d₀+d₁) := by
  have a : Match (xAxis qs 0 p₀) (yAxis qs 1 q) d₀ e := m.first
  have b : Match (xAxis qs 1 p₁) (yAxis qs 1 q) d₁ e := m.second
  have f := h.factor (by decide) a
  have g := h.factor (by decide) b
  have x := h.energy (i:=1) (j:=0) (k:=0) (by decide) (by decide) rfl p₀ q
  have y := h.energy (i:=0) (j:=0) (k:=1) (by decide) (by decide) rfl p₁ q
  obtain ⟨xb,yb⟩ := b.shifted_energy h (by decide) p₀
  obtain ⟨xa,ya⟩ := a.shifted_energy h (by decide) p₁
  dsimp only at x y
  rw [yb,xb] at x
  rw [ya,xa,show p₀-p₁ = -(p₁-p₀) by omega] at y
  exact combine _ _ _ _ _ _ _ _ _ _ _ f g x y


private theorem odd_four {z a : Int} (hz : z%2=1) (ha : a%4=0) : (z*a)%8 = a%8 := by
  have hz' : z-1 = 2*(z/2) := by omega
  have ha' : a = 4*(a/4) := by omega
  have c : z*a - a = 8*((z/2)*(a/4)) := by
    calc
      _ = (z-1)*a := by int_ring
      _ = (2*(z/2))*(4*(a/4)) := by rw [hz']; exact congrArg (fun x => 2*(z/2)*x) ha'
      _ = _ := by int_ring
  omega

private theorem parity_sum (zs : List Int) (h : ∀ z ∈ zs, z%2=1) :
    zs.sum%2 = (zs.length:Int)%2 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h z List.mem_cons_self
    rw [List.length_cons,List.sum_cons]
    omega

theorem Common.even (m : Common qs p₀ p₁ q d₀ d₁ e) : d₀%2=0 ∧ d₁%2=0 ∧ e%2=0 := by
  obtain ⟨hp,hr,hq⟩ := m.parity
  refine ⟨?_,?_,?_⟩
  · rcases m.first.xHole with h|h
    · omega
    have := whole_parity h
    omega
  · rcases m.second.xHole with h|h
    · omega
    have := whole_parity h
    omega
  · rcases m.first.yHole with h|h
    · omega
    have := whole_parity h
    omega

private theorem congruence {t a b e z d s D S : Int}
    (ht : t%2=1) (ha : a%2=0) (hb : b%2=0) (he : e%2=0) (hz : z%2=1)
    (hd : d%4=0) (hs : s%4=0) (hD : D%4=0) (hS : S%4=0)
    (eq : (19*t+a-b)*(d-s+D-S)+(z+e)*(d+s-D-S) = 38*t*(a+b)) :
    a%4 = b%4 := by
  have x := odd_four (z:=19*t+a-b) (a:=d-s+D-S) (by omega) (by omega)
  have y := odd_four (z:=z+e) (a:=d+s-D-S) (by omega) (by omega)
  have v := odd_four (z:=t) (a:=38*(a+b)) ht (by omega)
  rw [show 38*t*(a+b) = t*(38*(a+b)) by int_ring] at eq
  omega

/-- Both omitted column offsets have the same residue modulo four.
This uses the second moments in all four grids together. -/
theorem Common.same_residue (h : Board qs) (m : Common qs p₀ p₁ q d₀ d₁ e) :
    d₀%4=d₁%4 := by
  obtain ⟨hp,hr,hq⟩ := m.parity
  obtain ⟨a,b,c⟩ := m.even
  obtain ⟨⟨d,s⟩,⟨D,S⟩⟩ := m.modFour
  have y := parity_sum (yAxis qs 0 q) (by
    intro z hz
    have := whole_parity hz
    omega)
  have l : (yAxis qs 0 q).length = 19 := (whole_length ..).trans (h.y 0 (by decide))
  rw [l] at y
  exact congruence (by omega) a b c y d s D S (m.coupled h)

end Queen75.Eq19
