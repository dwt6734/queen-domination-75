import Queen75.HighPolys
import Queen75.IntRing

/-!
# Elimination of the third and fourth power sums

For each small grid take a linear combination of the two fourth-order
equations. Add the third-order equations with opposite signs between
the row classes and between the label classes. The two global equations
remove the remaining fourth powers. All coefficients and cancellations
are checked over the integers, including the final factorization.
-/
namespace Queen75.Full
open Queen75.ZI
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
theorem eliminate {q z w h x0 x1 A B u p X0 X1 a3 b3 c3 d3 a4 b4 c4 d4 : Int}
    (ex0 : x0 = 76*q + 380*((w-z)*(w-z))) (ex1 : x1 = 76*q + 380*((w+z)*(w+z)))
    (ea : A = 76*q + 19*(z*z)) (eb : B = 76*q + 19*(z*z))
    (ep : 5*(u+p) = -1406*q+133570*(w*w)+126540*(z*z))
    (em : u-p = 76*h)
    (s00 : LocalEq x0 X0 (19*z) A a3 a4 (19*w) u c3 c4)
    (s01 : LocalEq x0 X0 (-(19*z)) B b3 b4 (-(19*w)) p d3 d4)
    (s10 : LocalEq x1 X1 (19*z) A a3 a4 (-(19*w)) p d3 d4)
    (s11 : LocalEq x1 X1 (-(19*z)) B b3 b4 (19*w) u c3 c4)
    (g : GlobalEq (x0+x1) (X0+X1) 0 (A+B) (a3+b3) (a4+b4) 0 (u+p) (c3+d3) (c4+d4)) :
    14300*(h*h) = 3*(-q+30*w*w+90*z*z)*(331*q-55530*w*w+15810*z*z) := by
  obtain ⟨es00a,es00b,es00c⟩ := s00
  obtain ⟨es01a,es01b,es01c⟩ := s01
  obtain ⟨es10a,es10b,es10c⟩ := s10
  obtain ⟨es11a,es11b,es11c⟩ := s11
  obtain ⟨eg0,eg1⟩ := g
  have elim :
      10253958000*(u-p)^2 - 382251120*(5*(u+p))^2 - 1076498534400*(5*(u+p))*q +
      48542059651200*(5*(u+p))*w^2 + 45549697728000*(5*(u+p))*z^2 - 753796417920000*q^2 +
      67651613230281600*q*w^2 + 64072695523200000*q*z^2 + 356657429073816000*w^4 +
      751195820278176000*w^2*z^2 + 339208388064000000*z^4 =
    25 * (
      (-9723896*z + 251724616*w) * (B3 x0 X0 (19*z) A a3 a4 (19*w) u c3 c4) +
      -10062039 * (B4 x0 X0 (19*z) A a3 a4 (19*w) u c3 c4) +
      -2732561 * (B4r x0 X0 (19*z) A a3 a4 (19*w) u c3 c4) +
      (9723896*z + -251724616*w) * (B3 x0 X0 (-(19*z)) B b3 b4 (-(19*w)) p d3 d4) +
      -10062039 * (B4 x0 X0 (-(19*z)) B b3 b4 (-(19*w)) p d3 d4) +
      -2732561 * (B4r x0 X0 (-(19*z)) B b3 b4 (-(19*w)) p d3 d4) +
      (-9723896*z + -251724616*w) * (B3 x1 X1 (19*z) A a3 a4 (-(19*w)) p d3 d4) +
      -10062039 * (B4 x1 X1 (19*z) A a3 a4 (-(19*w)) p d3 d4) +
      -2732561 * (B4r x1 X1 (19*z) A a3 a4 (-(19*w)) p d3 d4) +
      (9723896*z + 251724616*w) * (B3 x1 X1 (-(19*z)) B b3 b4 (19*w) u c3 c4) +
      -10062039 * (B4 x1 X1 (-(19*z)) B b3 b4 (19*w) u c3 c4) +
      -2732561 * (B4r x1 X1 (-(19*z)) B b3 b4 (19*w) u c3 c4) +
      8621516 * (G4 (x0 + x1) (X0 + X1) 0 (A + B) (a3 + b3) (a4 + b4) 0 (u + p) (c3 + d3) (c4 + d4)) +
      16348968 * (G4r (x0 + x1) (X0 + X1) 0 (A + B) (a3 + b3) (a4 + b4) 0 (u + p) (c3 + d3) (c4 + d4))) := by
    rw [ex0,ex1,ea,eb]
    unfold B3 B4 B4r G4 G4r
    int_ring
  rw [es00a,es00b,es00c,es01a,es01b,es01c,es10a,es10b,es10c,es11a,es11b,es11c,eg0,eg1] at elim
  simp only [Int.mul_zero,Int.add_zero] at elim
  rw [ep,em] at elim
  apply Int.eq_of_mul_eq_mul_left (show (4141738560 : Int) ≠ 0 by decide)
  apply Int.sub_eq_zero.mp
  calc
    _ = 10253958000*(76*h)^2 - 382251120*(-1406*q+133570*(w*w)+126540*(z*z))^2 - 1076498534400*(-1406*q+133570*(w*w)+126540*(z*z))*q +
      48542059651200*(-1406*q+133570*(w*w)+126540*(z*z))*w^2 + 45549697728000*(-1406*q+133570*(w*w)+126540*(z*z))*z^2 - 753796417920000*q^2 +
      67651613230281600*q*w^2 + 64072695523200000*q*z^2 + 356657429073816000*w^4 +
      751195820278176000*w^2*z^2 + 339208388064000000*z^4 := by int_ring
    _ = 0 := elim

end Queen75.Full
