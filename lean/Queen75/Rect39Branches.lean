import Queen75.Rect39Residual
import Queen75.Rect39Span

/-!
# Only the aligned first-colour mean survives

The difference from the row mean need not be integral at the
outset. Work with raw sums, so that every calculation uses Int.
At the second-colour mean, the cubic equation E1 already gives
a parity obstruction modulo four. For the negative factor use
the factored quartic E4 directly instead of taking a resultant.
-/
namespace Queen75.Rect39
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

private theorem square_mod (x : Int) : x^2%4 = x%2 := by
  rw [show x^2=x*x by int_ring,Int.mul_emod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;> rw [h] <;> omega

private theorem not_odd (a u v : Int) (e : 19*a^2 - 2*a*u + u^2 - 19*v^2 = 0) :
    u%2 ≠ 1 := by
  intro hu
  have := square_mod a
  have := square_mod u
  have := square_mod v
  have m : (a*u)%2 = a%2 := by rw [Int.mul_emod,hu,Int.mul_one,Int.emod_emod]
  rw [Int.mul_assoc] at e
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
    rcases (show v%2=0 ∨ v%2=1 by omega) with hv|hv <;> omega

structure Conditions (d : Raw) : Prop extends More d where
  nz : d.U ≠ 0
  gap : d.D-d.S ≠ 0
  bounded : -37 ≤ d.D-d.S ∧ d.D-d.S ≤ 37
  sum : d.S + d.B + d.D + d.V = 0
  parity : (d.D-d.V+d.U)%2=1
  variance : (19*d.H-d.D^2)%4=0

variable {d : Raw}

theorem Conditions.e1 (c : Conditions d) : d.E1=0 :=
  (Int.mul_eq_zero.mp c.E1).resolve_left c.nz

private theorem Conditions.residue (c : Conditions d) (m : 19*d.B ≠ 18*d.D) :
    5*d.E0+(d.D-d.V)*(d.E1-d.E2)=0 := by
  have e := (Int.mul_eq_zero.mp c.E2).resolve_left (Int.mul_ne_zero c.nz (by omega))
  rw [c.E0,c.e1,e]
  simp

private theorem Conditions.not_second (c : Conditions d) (m : 19*d.B ≠ 18*d.D)
    (s : 19*d.B = 18*d.V) : False := by
  have e : 19*d.B-18*d.V=0 := by omega
  have pc : 6*(1009*d.D^2 - 2664*d.D*d.S + 612*d.D*d.V + 323*d.H - 380*d.K +
      2664*d.S*d.V + 380*d.U^2 + 40*d.U*d.V - 1618*d.V^2)=0 := by
    calc
      _ = d.E1 - (19*d.B-18*d.V)*(7733*d.B - 7548*d.D + 888*d.S - 240*d.U - 666*d.V) := by
        unfold Raw.E1
        int_ring
      _ = 0 := by rw [c.e1,e]; simp
  have like : d.D%2=d.V%2 := by
    simp only [Int.mul_assoc] at pc
    have := c.variance
    have := square_mod d.D
    have := square_mod d.V
    omega
  have q : -3330*(d.D-d.V)*(19*d.A^2 - 2*d.A*d.U + d.U^2 - 19*(d.V-d.S)^2)=0 := by
    calc
      _ = 5*d.E0+(d.D-d.V)*(d.E1-d.E2) - (19*d.B-18*d.V)*
          (6660*d.A*d.U + 3515*d.B*d.D - 3515*d.B*d.V - 3330*d.D^2 + 3330*d.D*d.V -
          3330*d.U^2) := by
        unfold Raw.E0 Raw.E1 Raw.E2
        int_ring
      _ = 0 := by rw [c.residue m,e]; simp
  have a := (Int.mul_eq_zero.mp q).resolve_left (Int.mul_ne_zero (by decide) (by omega))
  have := c.parity
  exact not_odd _ _ _ a (by omega)

theorem Conditions.linear (c : Conditions d) (h : 19*d.B ≠ 18*d.V) :
    d.A = d.U + d.V - d.S ∨ d.A = d.U - d.V + d.S := by
  have q := (Int.mul_eq_zero.mp c.E4).resolve_left (Int.mul_ne_zero c.nz (by omega))
  rw [Raw.E4,Int.mul_eq_zero] at q
  omega

private theorem Conditions.not_minus (c : Conditions d) (m : 19*d.B ≠ 18*d.D)
    (v : 19*d.B ≠ 18*d.V) (s : 19*d.B + 18*d.D = 36*d.S) : False := by
  have e : 19*d.B+18*d.D-36*d.S=0 := by omega
  have z := c.residue m
  have nz := c.gap
  have p := c.parity
  rcases c.linear v with ha|ha
  · have q : 119880*(d.D-d.S)*(d.D-d.U-d.V)*(d.D-2*d.S+d.U+d.V)=0 := by
      calc
        _ = 5*d.E0+(d.D-d.V)*(d.E1-d.E2) - (19*d.B+18*d.D-36*d.S)*
          (6660*d.A*d.U + 3515*d.B*d.D - 3515*d.B*d.V - 6660*d.D^2 + 6660*d.D*d.S +
            3330*d.D*d.V - 6660*d.S*d.V - 3330*d.U^2 + 3330*d.V^2) := by
          unfold Raw.E0 Raw.E1 Raw.E2
          rw [ha]
          int_ring
        _ = 0 := by rw [z,e]; simp
    simp only [Int.mul_eq_zero] at q
    omega
  · have q : 119880*(d.D-d.S)*(d.D+d.U-d.V)*(d.D-2*d.S-d.U+d.V)=0 := by
      calc
        _ = 5*d.E0+(d.D-d.V)*(d.E1-d.E2) - (19*d.B+18*d.D-36*d.S)*
          (6660*d.A*d.U + 3515*d.B*d.D - 3515*d.B*d.V - 6660*d.D^2 + 6660*d.D*d.S +
            3330*d.D*d.V - 6660*d.S*d.V - 3330*d.U^2 + 3330*d.V^2) := by
          unfold Raw.E0 Raw.E1 Raw.E2
          rw [ha]
          int_ring
        _ = 0 := by rw [z,e]; simp
    simp only [Int.mul_eq_zero] at q
    omega

theorem Conditions.first (c : Conditions d) : 19*d.B=18*d.D := by
  by_cases m : 19*d.B=18*d.D
  · exact m
  have v := c.not_second m
  exact False.elim (c.not_minus m v (((c.branch c.nz).resolve_left m).resolve_left v))

theorem Conditions.distinct (c : Conditions d) : d.D≠d.V := by
  have := c.first
  have := c.gap
  have := c.sum
  have := c.bounded
  omega

theorem Conditions.aligned (c : Conditions d) :
    ∃ t : Int, d.B=18*t ∧ d.D=19*t ∧ d.D≠d.V ∧
      (d.A=d.U+d.V-d.S ∨ d.A=d.U-d.V+d.S) := by
  have := c.first
  have := c.distinct
  exact ⟨d.D-d.B,by omega,by omega,c.distinct,c.linear (by omega)⟩

variable {qs : List Cell} {i j : Nat} {a : Int}

theorem Board.conditions (b : Board qs i j a) : Conditions (raw qs i j a) := by
  have := b.rj
  let p : Int := (i:Int)+j+a
  have h := Full.homogeneous_residues (p := p) (xs := H qs i j a)
    (fun _ hx => label_parity hx)
  have k := (Full.homogeneous_residues (p := (i:Int)+(1-(j:Int))+a) (xs := J qs i j a)
    (by intro x hx; have := label_parity hx; omega)).1
  rw [b.grid.lh] at h
  rw [b.grid.lj] at k
  simp only [show ((19:Nat):Int)=19 by rfl] at h k
  obtain ⟨d,bd⟩ := b.grid.discrepancy
  refine ⟨b.more,b.nonzero,d,bd,?_,?_,?_⟩
  · have := b.row_sum
    simp only [raw,data]
    omega
  · simp only [raw,data]
    unfold p at h
    omega
  · simp only [raw,data]
    have := square_mod (H qs i j a).sum
    rcases (show p%2=0 ∨ p%2=1 by omega) with e|e
    · have := h.2.1 e; omega
    · have := h.2.2 e; omega

theorem Board.aligned (b : Board qs i j a) :
    ∃ t : Int, (R qs j).sum=18*t ∧ (H qs i j a).sum=19*t ∧
      (H qs i j a).sum ≠ (J qs i j a).sum + U qs i j a ∧
      ((T qs i a).sum = (K qs i j a).sum - (Y qs j).sum ∨
       (T qs i a).sum = (Y qs j).sum - (J qs i j a).sum) := by
  obtain ⟨t,s,h,n,w⟩ := b.conditions.aligned
  refine ⟨t,s,h,n,?_⟩
  have e : (K qs i j a).sum - (J qs i j a).sum = 2*U qs i j a := label_difference _ _
  simp only [raw,data] at w
  omega

end Queen75.Rect39
