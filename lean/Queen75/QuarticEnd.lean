import Queen75.QuarticData

/-!
Arithmetic obstruction to a full 40 by 38 vacant grid. The accounting
bounds leave nine choices of the two absolute differences. The factored
quartic gives at most four residue classes for q modulo 5·11·13·19.
Only small residue tables and a 9 by 4 by 37 check of integer parameters
are required. The checks are reduced by the kernel.
-/
namespace Queen75.Full
open Queen75.Even

private def primeTest (p : Nat) :=
  (List.range p).all (fun i => (List.range p).all fun j =>
    decide ((i*j)%p = 0 → i = 0 ∨ j = 0))

private theorem prime_factor (x y : Int) (p : Nat) (hp : 0 < p)
    (test : primeTest p = true) (mul : x*y%p=0) : x%p=0 ∨ y%p=0 := by
  have := Int.emod_nonneg x (b:=p) (by omega)
  have := Int.emod_nonneg y (b:=p) (by omega)
  have := Int.emod_lt_of_pos x (b:=p) (by omega)
  have := Int.emod_lt_of_pos y (b:=p) (by omega)
  let i := (x%p).toNat
  let j := (y%p).toNat
  have pi : (i:Int) = x%p := by unfold i; omega
  have pj : (j:Int) = y%p := by unfold j; omega
  have i' := List.all_eq_true.mp test i (List.mem_range.mpr (by omega))
  have h := of_decide_eq_true (List.all_eq_true.mp i' j (List.mem_range.mpr (by omega)))
  have hh : ((i:Int)*j)%p = 0 := by rw [pi,pj,← Int.mul_emod,mul]
  rw [← Int.natCast_mul] at hh
  have := h (by omega)
  omega

private def residues (W Z : Int) : List Int :=
  [(3605*W+1520*Z)%13585, (2560*W+2565*Z)%13585,
   (1135*W+3990*Z)%13585, (90*W+5035*Z)%13585]

private theorem combine {q W f g : Int} (h5 : q%5=0) (h19 : (4*q+W)%19=0)
    (h11 : f%11=0) (h13 : g%13=0)
    (N P Q R : Int)
    (e : q-N = 8151*q+1430*(4*q+W)+P*(1235*f)+Q*(1045*g)+13585*R) :
    q%13585=N%13585 := by
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr h5
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr h19
  obtain ⟨c,hc⟩ := Int.dvd_iff_emod_eq_zero.mpr h11
  obtain ⟨d,hd⟩ := Int.dvd_iff_emod_eq_zero.mpr h13
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [e,hb,ha,hc,hd]
  refine Int.dvd_iff_emod_eq_zero.mp ⟨3*a+2*b+P*c+Q*d+R,?_⟩
  rw [← Int.mul_assoc 1235,← Int.mul_assoc 1045,
    show (1235:Int)*11=13585 by decide,show (1045:Int)*13=13585 by decide,
    Int.mul_left_comm P 13585,Int.mul_left_comm Q 13585]
  clear e hb ha hc hd h5 h19 h11 h13
  omega

private theorem crt {q W Z : Int} (h5 : q%5=0) (h19 : (4*q+W)%19=0)
    (h11 : (-q+30*W+90*Z)%11=0 ∨ (331*q-55530*W+15810*Z)%11=0)
    (h13 : (-q+30*W+90*Z)%13=0 ∨ (331*q-55530*W+15810*Z)%13=0) :
    q%13585 ∈ residues W Z := by
  simp only [residues,List.mem_cons,List.not_mem_nil,or_false]
  rcases h11 with x|x <;> rcases h13 with y|y
  · left
    exact combine h5 h19 x y _ (-4) (-8) (-2*q+29*W+88*Z) (by clear h5 h19 x y; omega)
  · right; left
    exact combine h5 h19 x y _ (-4) 10 (-256*q+42726*W-12129*Z) (by clear h5 h19 x y; omega)
  · right; right; left
    exact combine h5 h19 x y _ 4 (-8) (-122*q+20211*W-5694*Z) (by clear h5 h19 x y; omega)
  · right; right; right
    exact combine h5 h19 x y _ 4 10 (-376*q+62908*W-17911*Z) (by clear h5 h19 x y; omega)

private def pairs : List (Int × Int) :=
  [(361,55),(361,59),(3249,15),(3249,17),(3249,21),(3249,23),
   (3249,25),(3249,27),(3249,29)]

private def T (q W Z : Int) := 6*q + 7230*W + 6870*Z
private def A (q W Z : Int) := -q+30*W+90*Z
private def B (q W Z : Int) := 331*q-55530*W+15810*Z
private def candidate (Z : Int) (y : Nat) :=
  let w := (y:Int)
  decide (w%2=1 → w%19 ≠ 0 → 380*70300 ≤ T 500000 (w*w) Z →
    T 0 (w*w) Z ≤ 380*76300 → (Z,w) ∈ pairs)

private theorem pair_bound {q Z w : Int} (hq : 0 ≤ q ∧ q ≤ 500000) (hz : Z=361 ∨ Z=3249)
    (hw : -73 ≤ w ∧ w ≤ 73) (odd : w%2=1) (nw : w%19 ≠ 0)
    (lo : 380*70300 ≤ T q (w*w) Z) (hi : T q (w*w) Z ≤ 380*76300) :
    (Z,(w.natAbs:Int)) ∈ pairs := by
  have tab : (List.range 74).all (candidate Z) = true := by
    rcases hz with rfl|rfl <;> decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp tab w.natAbs (List.mem_range.mpr (by omega)))
  have h' : (w.natAbs:Int)*w.natAbs = w*w := by rw [← Int.natCast_mul,Int.natAbs_mul_self]
  apply h (by omega) (by omega) <;> unfold T at * <;> omega

private def squareMod (n p : Nat) : Bool :=
  (List.range p).any fun i => i*i%p == n%p

private def allowed (D : Int) : Bool :=
  let n := D.toNat / 14300
  decide (0 ≤ D ∧ D%14300 = 0) && squareMod n 81 && squareMod n 143 && squareMod n 31

private def survivors (q y Z : Int) :=
  Z = 3249 ∧ ((y = 23 ∧ q = 145080) ∨ (y = 25 ∧ q = 153720) ∨ (y = 27 ∧ q = 163080))

private def sieve (q y Z : Int) : Bool :=
  let W := y*y
  let total := T q W Z
  let D := 3*A q W Z*B q W Z
  decide (380*70300 ≤ total ∧ total ≤ 380*76300) == false ||
    !allowed D || decide (Z = 3249 ∧ ((y = 23 ∧ q = 145080) ∨
      (y = 25 ∧ q = 153720) ∨ (y = 27 ∧ q = 163080)))

private def row (p : Int × Int) :=
  (residues (p.2*p.2) p.1).all fun a =>
    (List.range 37).all fun k => sieve (a+13585*(k:Int)) p.2 p.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem small_table : pairs.all row = true := by decide +kernel

private theorem sqMod_ok (x p : Nat) (hp : 0 < p) : squareMod (x*x) p = true :=
  List.any_eq_true.mpr ⟨x%p,List.mem_range.mpr (Nat.mod_lt x hp),
    beq_iff_eq.mpr (Nat.mul_mod x x p).symm⟩

private theorem passes (h : Int) : allowed (14300*(h*h)) = true := by
  have hn : 0 ≤ h*h := by rw [← Int.natAbs_mul_self]; omega
  have e : (14300*(h*h)).toNat/14300 = h.natAbs*h.natAbs := by
    rw [← Int.natAbs_mul_self]
    omega
  simp only [allowed,e,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨by omega,sqMod_ok _ _ (by decide)⟩,sqMod_ok _ _ (by decide)⟩,
    sqMod_ok _ _ (by decide)⟩

private theorem narrow {q Z y h : Int} (hp : (Z,y) ∈ pairs) (hq : 0 ≤ q ∧ q ≤ 500000)
    (lo : 380*70300 ≤ T q (y*y) Z) (hi : T q (y*y) Z ≤ 380*76300)
    (m5 : q%5 = 0) (m19 : (4*q+y*y)%19 = 0)
    (quart : 14300*(h*h) = 3*A q (y*y) Z*B q (y*y) Z) :
    survivors q y Z := by
  rw [Int.mul_assoc 3] at quart
  have prime (p : Nat) (hp : p = 11 ∨ p = 13) :
      A q (y*y) Z % p = 0 ∨ B q (y*y) Z % p = 0 := by
    apply prime_factor _ _ p (by omega)
    · rcases hp with rfl|rfl <;> decide +kernel
    · rcases hp with rfl|rfl <;> norm_cast <;> omega
  have m := crt (W:=y*y) (Z:=Z) m5 m19 (prime 11 (.inl rfl)) (prime 13 (.inr rfl))
  have hs : row (Z,y) = true := List.all_eq_true.mp small_table (Z,y) hp
  have tt := List.all_eq_true.mp hs _ m
  have ck : sieve (q%13585+13585*((q/13585).toNat:Int)) y Z = true :=
    List.all_eq_true.mp tt _ (List.mem_range.mpr (by omega))
  rw [show q%13585+13585*((q/13585).toNat:Int) = q by omega] at ck
  have ok : allowed (3*A q (y*y) Z*B q (y*y) Z) = true := by
    rw [Int.mul_assoc 3,← quart]
    exact passes _
  simpa only [sieve,ok,lo,hi,and_self,decide_true,show (true == false) = false by decide,Bool.not_true,
    Bool.false_or,decide_eq_true_eq] using ck

/-- The middle case would give a triple of sum 78t and squared sum
2090+78t². Subtracting 26t from each term gives a zero-sum triple
with squared sum 15 modulo 25, which is impossible. -/
private theorem no_triple {r : List Int} {t : Int} (ht : -1 ≤ t ∧ t ≤ 1)
    (hl : r.length = 3) (hs : r.sum = 78*t) (he : sq r-78*t*t = 2090) : False := by
  match r with
  | [x,y,z] =>
    simp only [sq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs he
    have tab : (List.range 25).all (fun i => (List.range 25).all fun j =>
        let a := (i:Int)
        let b := (j:Int)
        decide ((a*a+b*b+(-a-b)*(-a-b))%25 ≠ 15)) = true := by decide +kernel
    let a := x-26*t
    let b := y-26*t
    let c := z-26*t
    have e : a+b+c = 0 := by unfold a b c; omega
    have f : (a*a+b*b+c*c)%25 = 15 := by
      unfold a b c
      rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with rfl|rfl|rfl <;>
        simp only [Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,Int.mul_one,Int.one_mul,
          Int.zero_mul,Int.mul_zero,Int.mul_assoc] <;> omega
    have r1 := List.all_eq_true.mp tab (a%25).toNat (List.mem_range.mpr (by omega))
    have r2 := of_decide_eq_true (List.all_eq_true.mp r1 (b%25).toNat (List.mem_range.mpr (by omega)))
    rw [Int.toNat_of_nonneg (show 0 ≤ a%25 by omega),
        Int.toNat_of_nonneg (show 0 ≤ b%25 by omega)] at r2
    apply r2
    have ce : (- (a%25) - b%25)%25 = c%25 := by omega
    have mx := Int.mul_emod a a 25
    have my := Int.mul_emod b b 25
    have mz := Int.mul_emod c c 25
    have mw := Int.mul_emod (-(a%25)-b%25) (-(a%25)-b%25) 25
    rw [ce] at mw
    omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

/-- The only three tuples surviving the congruences force the
repeat contribution to be -94, 2090, or 4406. The two extreme
values violate the board bounds and the middle one fails modulo 25. -/
theorem quartic_end {q z w v t : Int} {r : List Int} (h : Int) (data : QuarticData q z w v t r)
    (quart : 14300*(h*h) = 3*(-q+30*w*w+90*z*z)*(331*q-55530*w*w+15810*z*z)) :
    False := by
  have hz : z*z = 361 ∨ z*z = 3249 := by
    rcases data.hz with rfl|rfl|rfl|rfl <;> decide
  have vs : 0 ≤ v*v ∧ v*v ≤ 324 := by
    have := data.hv
    have nn : 0 ≤ v*v := by rw [← Int.natAbs_mul_self]; omega
    have u := Int.mul_nonneg (a := 18-v) (b := 18+v) (by omega) (by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add] at u
    omega
  have acc := data.acc
  rw [Int.mul_assoc 7230, Int.mul_assoc 6870, Int.mul_assoc 1500] at acc
  have nr := data.nr
  have lo : 380*70300 ≤ T q (w*w) (z*z) := by unfold T; omega
  have hi : T q (w*w) (z*z) ≤ 380*76300 := by unfold T; omega
  have hb := pair_bound data.hq hz data.hw data.odd data.nw lo hi
  have y2 : (w.natAbs:Int)*w.natAbs = w*w := by rw [← Int.natCast_mul,Int.natAbs_mul_self]
  rw [Int.mul_assoc 30,Int.mul_assoc 90,Int.mul_assoc 55530,Int.mul_assoc 15810] at quart
  have out := narrow (h:=h) hb data.hq (by rwa [y2]) (by rwa [y2]) data.mod5
    (by rw [y2]; exact data.mod19) (by rw [y2]; exact quart)
  have hv := data.hv
  have vw := data.vw
  obtain ⟨ez,e⟩ := out
  rw [ez,← y2] at acc
  clear hz hb lo hi y2 quart vs
  rcases e with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩
  · rw [e1,e2] at acc
    rcases (show v=15 ∨ v= -15 by omega) with rfl|rfl <;> omega
  · rw [e1,e2] at acc
    apply no_triple data.ht data.lr data.sr
    rcases (show v=13 ∨ v= -13 by omega) with rfl|rfl <;> omega
  · rw [e1,e2] at acc
    rcases (show v=11 ∨ v= -11 by omega) with rfl|rfl <;> omega

end Queen75.Full
