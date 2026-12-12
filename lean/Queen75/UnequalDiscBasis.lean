import Queen75.UnequalDiscData
import Queen75.Complete

/-!
# IV.3. Checking certificates for the integer quadratic in W

Complete the square, obtaining (550 W − b)² = b² + 1100 c.
A witness t brackets D = b² + 1100 c between t² and (t+1)² if D ≥ 0.
If D = t², both signs are tested for nonnegative integer roots. Each
retained root must occur in the explicit list of small candidates.
-/
namespace Queen75.Unequal.Quadratic

def keep (r u : List Int) (m : Bool) (h : Nat) (a : Int) : Bool :=
  decide (a < 0) || !(a % 550 == 0) || smallCandidates.contains (r,u,m,h,a / 550)

def check (r u : List Int) (m : Bool) (h : Nat) (b c t : Int) : Bool :=
  let D := b*b + 1100*c
  decide (D < 0) ||
  (decide (t*t ≤ D) && decide (D < (t+1)*(t+1)) &&
    (!(D == t*t) || (keep r u m h (b+t) && keep r u m h (b-t))))

def linear (m : Bool) (q R : Int) := 42280 * R - (if m then 56650 else 35700) * q
def constant (m : Bool) (q R Z : Int) :=
  (if m then 176275 else 44100) * q^2 - (if m then 107660 else 35280) * q * R +
    43806 * R^2 - 367500 * Z

abbrev radix : Nat := 100000000000

def verify (r u : List Int) (m : Bool) (R Z : Int) : Nat → Nat → Bool
  | 0, _ => true
  | h+1, ts =>
    let q := 4 * (h:Int)^2
    check r u m h (linear m q R) (constant m q R Z) (ts % radix : Nat) &&
      verify r u m R Z h (ts / radix)

theorem keep_ok {r u : List Int} {m : Bool} {h : Nat} {a W : Int}
    (ok : keep r u m h a = true) (e : a = 550*W) (hw : 0 ≤ W) :
    (r,u,m,h,W) ∈ smallCandidates := by
  have nonneg : ¬ a < 0 := by omega
  have mod : a % 550 = 0 := by omega
  have div : a / 550 = W := by omega
  simpa [keep,nonneg,mod,div] using ok

private theorem squeeze {t s : Int} (ht : 0 ≤ t) (ls : t*t ≤ s*s)
    (us : s*s < (t+1)*(t+1)) : s=t ∨ s= -t := by
  by_cases he : s=t ∨ s= -t
  · exact he
  exfalso
  rcases (show t+1 ≤ s ∨ s ≤ -(t+1) ∨ (-t < s ∧ s < t) by omega) with hlo|hhi|hm
  · exact (Int.not_le_of_gt us) (Int.mul_le_mul hlo hlo (by omega) (by omega))
  · have hn : t+1 ≤ -s := by omega
    have := Int.mul_le_mul hn hn (by omega) (by omega)
    rw [Int.neg_mul_neg] at this
    omega
  · have := Int.mul_pos (a:=t+s) (b:=t-s) (by omega) (by omega)
    rw [Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm s t] at this
    omega

theorem check_ok {r u : List Int} {m : Bool} {h : Nat} {b c t W : Int}
    (ok : check r u m h b c t = true) (ht : 0 ≤ t)
    (e : 275 * W^2 = b * W + c) (hw : 0 ≤ W) :
    (r,u,m,h,W) ∈ smallCandidates := by
  have sq : b*b+1100*c = (550*W-b)*(550*W-b) := by
    rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul] at e
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_assoc,Int.mul_assoc,
      Int.mul_left_comm W,Int.mul_left_comm b,Int.mul_comm W b]
    omega
  have nn : 0 ≤ b*b+1100*c := by rw [sq,← Int.natAbs_mul_self]; omega
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with neg|⟨⟨lo,hi⟩,rest⟩
  · omega
  have sign := squeeze (s:=550*W-b) ht (by omega) (by omega)
  have exactSq : b*b+1100*c=t*t := by
    rw [sq]
    rcases sign with e|e
    · rw [e]
    · rw [e,Int.neg_mul_neg]
  rcases rest with bad|⟨good1,good2⟩
  · simp [exactSq] at bad
  · rcases sign with e|e
    · exact keep_ok good1 (by omega) hw
    · exact keep_ok good2 (by omega) hw

theorem verify_ok {r u : List Int} {m : Bool} {h n ts : Nat} {R Z W : Int}
    (ok : verify r u m R Z n ts = true) (hh : h < n) (hw : 0 ≤ W)
    (eqn : 275*W^2 = linear m (4 * (h:Int)^2) R * W + constant m (4 * (h:Int)^2) R Z) :
    (r,u,m,h,W) ∈ smallCandidates := by
  induction n generalizing ts with
  | zero => omega
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at ok
    by_cases hc : h = n
    · subst n
      exact check_ok ok.1 (by omega) eqn hw
    · exact ih ok.2 (by omega)

end Queen75.Unequal.Quadratic

namespace Queen75.Unequal.Quadratic

def table : List (List Int × List Int) → List (Nat × Nat) → Bool
  | [], [] => true
  | (r,u)::ps,(a,b)::cs =>
    (!(ZI.fourth r == ZI.fourth u) ||
      (verify r u false (Even.sq r) (ZI.fourth r) 334 a &&
       verify r u true (Even.sq r) (ZI.fourth r) 334 b)) && table ps cs
  | _, _ => false

def Passed (ps : List (List Int × List Int)) :=
  ∀ ⦃r u : List Int⦄ ⦃m : Bool⦄ ⦃h : Nat⦄ ⦃W : Int⦄,
    (r,u) ∈ ps → ZI.fourth r = ZI.fourth u → h ≤ 333 → 0 ≤ W →
    275*W^2 = linear m (4 * (h:Int)^2) (Even.sq r) * W +
       constant m (4 * (h:Int)^2) (Even.sq r) (ZI.fourth r) →
    (r,u,m,h,W) ∈ smallCandidates

theorem pass {ps : List (List Int × List Int)} {cs : List (Nat × Nat)}
    (ok : table ps cs = true) : Passed ps := by
  intro r u m h W hp he hh hw eqn
  induction ps generalizing cs with
  | nil => contradiction
  | cons z ps ih =>
    obtain ⟨p,q⟩ := z
    cases cs with
    | nil => contradiction
    | cons ab cs =>
      obtain ⟨a,b⟩ := ab
      rw [table,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hp with e|hp
      · cases e
        have v := ok.1
        simp only [beq_iff_eq.mpr he,Bool.not_true,Bool.false_or,Bool.and_eq_true] at v
        cases m
        · exact verify_ok v.1 (by omega) hw eqn
        · exact verify_ok v.2 (by omega) hw eqn
      · exact ih ok.2 hp

theorem merge (ps : List (List Int × List Int)) (n : Nat)
    (a : Passed (ps.take n)) (b : Passed (ps.drop n)) : Passed ps := by
  intro r u m h W hp
  rw [←List.take_append_drop n ps] at hp
  rcases List.mem_append.mp hp with l|r
  · exact a l
  · exact b r

end Queen75.Unequal.Quadratic
