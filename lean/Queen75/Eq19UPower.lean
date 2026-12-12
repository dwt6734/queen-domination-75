import Queen75.Eq19UMajor

/-! Conversion of triangular coefficients to power sums. -/
namespace Queen75.Unequal
open ZI Poly

set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option Elab.async false

private theorem powers0 {i j k a b c t R T W A B C F G : Int}
    (hi : 2*i-R = 0)
    (hj : 8*j-R^2-2*T = 0)
    (hk : 2*k-G^2+W = 0)
    (ha : 2*a-t^2-A = 0)
    (hb : 6*b-t^3-3*t*A-2*B = 0)
    (hc : 24*c-t^4-6*t^2*A-3*A^2-8*t*B-6*C = 0)
    (hr : -44100*F^4 + 315000*F^3*G - 500325*F^2*G^2 - 71400*F^2*k + 70560*F^2*i + 315000*F*G^3 + 180000*F*G*k - 252000*F*G*i - 119350*G^4 - 114400*G^2*k + 130760*G^2*i + 1100*k^2 + 169120*k*i - 910224*i^2 + 1470000*j = 0)
    (h2 : -35*F^2 - 35*G^2 - 20*k - 112*i + 140*a = 0)
    (h3 : 245*F^3 + 385*F^2*G + 245*F*G^2 + 140*F*k + 784*F*i + 385*G^3 + 220*G*k + 672*G*i + 1960*b = 0)
    (h4 : -99225*F^4 - 680575*F^2*G^2 - 64400*F^2*k - 282240*F^2*i - 244475*G^4 - 147400*G^2*k - 166040*G^2*i + 23100*k^2 - 88480*k*i - 592704*i^2 + 1470000*c = 0)
    (hf : F = -2*t) (hg : G = 0) :
    367500*T - (44100*(4*t^2)^2 - 35700*(4*t^2)*W - 35280*(4*t^2)*R - 275*W^2 + 42280*W*R + 43806*R^2) = 0 ∧
    140*A - (35*(4*t^2) - 20*W + 112*R) = 0 ∧
    245*B - (245*t^3) = 0 ∧
    1470000*C - (121275*(4*t^2)^2 - 23800*(4*t^2)*W - 23520*(4*t^2)*R - 38100*W^2 + 79520*W*R + 122304*R^2) = 0 := by
  rw [hg] at hk
  rw [hf,hg] at hr h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : 1 * (367500*T - (44100*(4*t^2)^2 - 35700*(4*t^2)*W - 35280*(4*t^2)*R - 275*W^2 + 42280*W*R + 43806*R^2)) = 
        (-183750) * (8*j-R^2-2*T) +
        (1) * (-44100*(-2*t)^4 + 315000*(-2*t)^3*(0) - 500325*(-2*t)^2*(0)^2 - 71400*(-2*t)^2*k + 70560*(-2*t)^2*i + 315000*(-2*t)*(0)^3 + 180000*(-2*t)*(0)*k - 252000*(-2*t)*(0)*i - 119350*(0)^4 - 114400*(0)^2*k + 130760*(0)^2*i + 1100*k^2 + 169120*k*i - 910224*i^2 + 1470000*j) +
        (275*W - 84560*i - 550*k + 142800*t^2) * (2*k-(0)^2+W) +
        (227556*R + 42280*W + 455112*i - 141120*t^2) * (2*i-R) := by int_ring
    rw [hj, hr, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 1 * (140*A - (35*(4*t^2) - 20*W + 112*R)) = 
        (-140) * (2*a-t^2-A) +
        (2) * (-35*(-2*t)^2 - 35*(0)^2 - 20*k - 112*i + 140*a) +
        (20) * (2*k-(0)^2+W) +
        (112) * (2*i-R) := by int_ring
    rw [ha, h2, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 8 * (245*B - (245*t^3)) = 
        (-980) * (6*b-t^3-3*t*A-2*B) +
        (2940*t) * (2*a-t^2-A) +
        (3) * (245*(-2*t)^3 + 385*(-2*t)^2*(0) + 245*(-2*t)*(0)^2 + 140*(-2*t)*k + 784*(-2*t)*i + 385*(0)^3 + 220*(0)*k + 672*(0)*i + 1960*b) +
        (-42*t) * (-35*(-2*t)^2 - 35*(0)^2 - 20*k - 112*i + 140*a) := by int_ring
    rw [hb, ha, h3, h2] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 1 * (1470000*C - (121275*(4*t^2)^2 - 23800*(4*t^2)*W - 23520*(4*t^2)*R - 38100*W^2 + 79520*W*R + 122304*R^2)) = 
        (-245000) * (24*c-t^4-6*t^2*A-3*A^2-8*t*B-6*C) +
        (980000*t) * (6*b-t^3-3*t*A-2*B) +
        (735000*A + 1470000*a - 2205000*t^2) * (2*a-t^2-A) +
        (4) * (-99225*(-2*t)^4 - 680575*(-2*t)^2*(0)^2 - 64400*(-2*t)^2*k - 282240*(-2*t)^2*i - 244475*(0)^4 - 147400*(0)^2*k - 166040*(0)^2*i + 23100*k^2 - 88480*k*i - 592704*i^2 + 1470000*c) +
        (-3000*t) * (245*(-2*t)^3 + 385*(-2*t)^2*(0) + 245*(-2*t)*(0)^2 + 140*(-2*t)*k + 784*(-2*t)*i + 385*(0)^3 + 220*(0)*k + 672*(0)*i + 1960*b) +
        (-21000*a - 16800*i - 3000*k + 21000*t^2) * (-35*(-2*t)^2 - 35*(0)^2 - 20*k - 112*i + 140*a) +
        (38100*W - 159040*i - 76200*k + 95200*t^2) * (2*k-(0)^2+W) +
        (122304*R + 79520*W + 244608*i - 94080*t^2) * (2*i-R) := by int_ring
    rw [hc, hb, ha, h4, h3, h2, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega

private theorem powers1 {i j k a b c t R T W A B C F G : Int}
    (hi : 2*i-R = 0)
    (hj : 8*j-R^2-2*T = 0)
    (hk : 2*k-G^2+W = 0)
    (ha : 2*a-t^2-A = 0)
    (hb : 6*b-t^3-3*t*A-2*B = 0)
    (hc : 24*c-t^4-6*t^2*A-3*A^2-8*t*B-6*C = 0)
    (hr : -44100*F^4 + 315000*F^3*G - 500325*F^2*G^2 - 71400*F^2*k + 70560*F^2*i + 315000*F*G^3 + 180000*F*G*k - 252000*F*G*i - 119350*G^4 - 114400*G^2*k + 130760*G^2*i + 1100*k^2 + 169120*k*i - 910224*i^2 + 1470000*j = 0)
    (h2 : -35*F^2 - 35*G^2 - 20*k - 112*i + 140*a = 0)
    (h3 : 245*F^3 + 385*F^2*G + 245*F*G^2 + 140*F*k + 784*F*i + 385*G^3 + 220*G*k + 672*G*i + 1960*b = 0)
    (h4 : -99225*F^4 - 680575*F^2*G^2 - 64400*F^2*k - 282240*F^2*i - 244475*G^4 - 147400*G^2*k - 166040*G^2*i + 23100*k^2 - 88480*k*i - 592704*i^2 + 1470000*c = 0)
    (hf : F = 0) (hg : G = -2*t) :
    367500*T - (176275*(4*t^2)^2 - 56650*(4*t^2)*W - 107660*(4*t^2)*R - 275*W^2 + 42280*W*R + 43806*R^2) = 0 ∧
    140*A - (55*(4*t^2) - 20*W + 112*R) = 0 ∧
    245*B - (785*t^3-30*t*W-42*t*R) = 0 ∧
    1470000*C - (583975*(4*t^2)^2 - 53600*(4*t^2)*W - 251440*(4*t^2)*R - 38100*W^2 + 79520*W*R + 122304*R^2) = 0 := by
  rw [hg] at hk
  rw [hf,hg] at hr h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : 1 * (367500*T - (176275*(4*t^2)^2 - 56650*(4*t^2)*W - 107660*(4*t^2)*R - 275*W^2 + 42280*W*R + 43806*R^2)) = 
        (-183750) * (8*j-R^2-2*T) +
        (1) * (-44100*(0)^4 + 315000*(0)^3*(-2*t) - 500325*(0)^2*(-2*t)^2 - 71400*(0)^2*k + 70560*(0)^2*i + 315000*(0)*(-2*t)^3 + 180000*(0)*(-2*t)*k - 252000*(0)*(-2*t)*i - 119350*(-2*t)^4 - 114400*(-2*t)^2*k + 130760*(-2*t)^2*i + 1100*k^2 + 169120*k*i - 910224*i^2 + 1470000*j) +
        (275*W - 84560*i - 550*k + 227700*t^2) * (2*k-(-2*t)^2+W) +
        (227556*R + 42280*W + 455112*i - 430640*t^2) * (2*i-R) := by int_ring
    rw [hj, hr, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 1 * (140*A - (55*(4*t^2) - 20*W + 112*R)) = 
        (-140) * (2*a-t^2-A) +
        (2) * (-35*(0)^2 - 35*(-2*t)^2 - 20*k - 112*i + 140*a) +
        (20) * (2*k-(-2*t)^2+W) +
        (112) * (2*i-R) := by int_ring
    rw [ha, h2, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 8 * (245*B - (785*t^3-30*t*W-42*t*R)) = 
        (-980) * (6*b-t^3-3*t*A-2*B) +
        (2940*t) * (2*a-t^2-A) +
        (3) * (245*(0)^3 + 385*(0)^2*(-2*t) + 245*(0)*(-2*t)^2 + 140*(0)*k + 784*(0)*i + 385*(-2*t)^3 + 220*(-2*t)*k + 672*(-2*t)*i + 1960*b) +
        (-42*t) * (-35*(0)^2 - 35*(-2*t)^2 - 20*k - 112*i + 140*a) +
        (240*t) * (2*k-(-2*t)^2+W) +
        (-336*t) * (2*i-R) := by int_ring
    rw [hb, ha, h3, h2, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega
  · have e : 1 * (1470000*C - (583975*(4*t^2)^2 - 53600*(4*t^2)*W - 251440*(4*t^2)*R - 38100*W^2 + 79520*W*R + 122304*R^2)) = 
        (-245000) * (24*c-t^4-6*t^2*A-3*A^2-8*t*B-6*C) +
        (980000*t) * (6*b-t^3-3*t*A-2*B) +
        (735000*A + 1470000*a - 2205000*t^2) * (2*a-t^2-A) +
        (4) * (-99225*(0)^4 - 680575*(0)^2*(-2*t)^2 - 64400*(0)^2*k - 282240*(0)^2*i - 244475*(-2*t)^4 - 147400*(-2*t)^2*k - 166040*(-2*t)^2*i + 23100*k^2 - 88480*k*i - 592704*i^2 + 1470000*c) +
        (-3000*t) * (245*(0)^3 + 385*(0)^2*(-2*t) + 245*(0)*(-2*t)^2 + 140*(0)*k + 784*(0)*i + 385*(-2*t)^3 + 220*(-2*t)*k + 672*(-2*t)*i + 1960*b) +
        (-21000*a - 16800*i - 3000*k + 21000*t^2) * (-35*(0)^2 - 35*(-2*t)^2 - 20*k - 112*i + 140*a) +
        (38100*W - 159040*i - 76200*k + 366800*t^2) * (2*k-(-2*t)^2+W) +
        (122304*R + 79520*W + 244608*i - 1005760*t^2) * (2*i-R) := by int_ring
    rw [hc, hb, ha, h4, h3, h2, hk, hi] at e
    simp only [Int.mul_zero,Int.add_zero] at e
    omega

def discR (m : Bool) (R W t : Int) : Int :=
  (if m then 176275 else 44100)*(4*t^2)^2 - (if m then 56650 else 35700)*(4*t^2)*W -
    (if m then 107660 else 35280)*(4*t^2)*R - 275*W^2 + 42280*W*R + 43806*R^2

def minor2 (m : Bool) (R W t : Int) : Int :=
  (if m then 55 else 35)*(4*t^2) - 20*W + 112*R

def minor3 (m : Bool) (R W t : Int) : Int :=
  if m then 785*t^3-30*t*W-42*t*R else 245*t^3

def minor4 (m : Bool) (R W t : Int) : Int :=
  (if m then 583975 else 121275)*(4*t^2)^2 - (if m then 53600 else 23800)*(4*t^2)*W -
    (if m then 251440 else 23520)*(4*t^2)*R - 38100*W^2 + 79520*W*R + 122304*R^2

structure Power (m : Bool) (R W : Int) (y : List Int) : Prop where
  two : 140*Even.sq y=minor2 m R W y.sum
  three : 245*cube y=minor3 m R W y.sum
  four : 1470000*fourth y=minor4 m R W y.sum

theorem minor_powers {r u x y f g : List Int} {m : Bool}
    (hp : Eqs (data r u x y f g)) (sr : r.sum=0)
    (hf : E f 1 = if m then 0 else -2*y.sum)
    (hg : E g 1 = if m then -2*y.sum else 0) :
    367500*fourth r = discR m (Even.sq r) (Even.sq g) y.sum ∧
      Power m (Even.sq r) (Even.sq g) y := by
  have hi : 2*H r 2-Even.sq r=0 := by
    have h := H_mul2 r
    simp [sr] at h
    omega
  have hj : 8*H r 4-(Even.sq r)^2-2*fourth r=0 := by
    have h := H_mul4 r
    simp [sr] at h
    omega
  have hk : 2*E g 2-(E g 1)^2+Even.sq g=0 := by
    rw [E_one,twice_E_two]
    int_ring
  have ha : 2*H y 2-y.sum^2-Even.sq y=0 := by
    have := H_mul2 y
    omega
  have hb : 6*H y 3-y.sum^3-3*y.sum*Even.sq y-2*cube y=0 := by
    have := H_mul3 y
    omega
  have hc : 24*H y 4-y.sum^4-6*y.sum^2*Even.sq y-3*(Even.sq y)^2-8*y.sum*cube y-6*fourth y=0 := by
    rw [H_mul4]
    int_ring
  have hr := hzr4 hp
  have h2 := hzy2 hp
  have h3 := hzy3 hp
  have h4 := hzy4 hp
  simp only [zr4,zy2,zy3,zy4,data] at hr h2 h3 h4
  cases m with
  | false =>
    obtain ⟨p,q,v,w⟩ := powers0 hi hj hk ha hb hc hr h2 h3 h4 hf hg
    exact ⟨Int.sub_eq_zero.mp p,Int.sub_eq_zero.mp q,Int.sub_eq_zero.mp v,Int.sub_eq_zero.mp w⟩
  | true =>
    obtain ⟨p,q,v,w⟩ := powers1 hi hj hk ha hb hc hr h2 h3 h4 hf hg
    exact ⟨Int.sub_eq_zero.mp p,Int.sub_eq_zero.mp q,Int.sub_eq_zero.mp v,Int.sub_eq_zero.mp w⟩

theorem both_powers {r u x y f g : List Int}
    (a : Single r y f g) (b : Single u x (f.map Neg.neg) g)
    (sr : r.sum=0) (su : u.sum=0) (sq : Even.sq r=Even.sq u)
    (hp : Eqs (data r u x y f g)) (z : E f 1=0 ∨ E g 1=0) :
    ∃ m : Bool, x.sum = (if m then y.sum else -y.sum) ∧
      fourth r=fourth u ∧ 367500*fourth r = discR m (Even.sq r) (Even.sq g) y.sum ∧
      Power m (Even.sq r) (Even.sq g) x ∧ Power m (Even.sq r) (Even.sq g) y := by
  have qx := hzx1 hp
  have qy := hzy1 hp
  simp only [zx1,zy1,data,H_one] at qx qy
  have v : ∃ m : Bool, x.sum = (if m then y.sum else -y.sum) ∧
      E f 1 = (if m then 0 else -2*y.sum) ∧ E g 1 = (if m then -2*y.sum else 0) := by
    rcases z with e|e
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]; omega
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true,↓reduceIte]; omega
  obtain ⟨m,hx,hf,hg⟩ := v
  have a' : Single r y ((f.map Neg.neg).map Neg.neg) g := by
    simpa [List.map_map,Function.comp_def] using a
  have hp' := centered_rows b a' su sr
  have hf' : E (f.map Neg.neg) 1 = if m then 0 else -2*x.sum := by
    rw [E_neg]
    cases m <;> simp at hx hf ⊢ <;> omega
  have hg' : E g 1 = if m then -2*x.sum else 0 := by
    cases m <;> simp at hx hg ⊢ <;> omega
  obtain ⟨ay,py⟩ := minor_powers hp sr hf hg
  obtain ⟨ax,px⟩ := minor_powers hp' su hf' hg'
  rw [← sq] at ax px
  have h : x.sum^2=y.sum^2 := by
    rw [hx]
    cases m <;> simp <;> int_ring
  unfold discR at ax ay
  rw [h] at ax
  exact ⟨m,hx,by omega,ay,px,py⟩

end Queen75.Unequal
