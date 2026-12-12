import Std
import Lean.Elab.Tactic.Basic

/-!
# Checked polynomial identities over the integers

The tactic at the end of this file reifies both sides of an equality.
The only certificate supplied for equality of the normal forms is
reflexivity. The kernel runs the normalizer when it checks that certificate.
The proofs of evaluation below do not assume that any input is sorted.
-/
namespace Queen75.IntRing

abbrev Mon := List Nat
abbrev Env := List Int

def monVal (v : Env) : Mon → Int
  | [] => 1
  | i :: is => v.getD i 0 * monVal v is

private def insertVar (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: js => if i.ble j then i :: j :: js else j :: insertVar i js

private theorem insertVal (v : Env) (i : Nat) (m : Mon) :
    monVal v (insertVar i m) = v.getD i 0 * monVal v m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    rw [insertVar]
    split
    · rfl
    · rw [monVal,monVal,ih,Int.mul_left_comm]

private def timesMon : Mon → Mon → Mon
  | [], m => m
  | i :: is, m => insertVar i (timesMon is m)

private theorem timesVal (v : Env) (m n : Mon) :
    monVal v (timesMon m n) = monVal v m * monVal v n := by
  induction m with
  | nil => simp [timesMon,monVal]
  | cons i is ih => rw [timesMon,insertVal,ih,monVal,Int.mul_assoc]

/-- Compare variable multisets by the first differing multiplicity.
Treat the end marker as larger than every variable, so multiplying both
monomials by the same third monomial preserves the order. -/
private def order : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | i :: is, j :: js =>
      if i == j then order is js else if i.ble j then .lt else .gt

private theorem order_eq {m n : Mon} (h : order m n = .eq) : m = n := by
  induction m generalizing n with
  | nil => cases n <;> simp [order] at h ⊢
  | cons i is ih =>
    cases n with
    | nil => simp [order] at h
    | cons j js =>
      rw [order] at h
      split at h
      · rename_i he
        rw [beq_iff_eq.mp he,ih h]
      · split at h <;> contradiction

inductive Poly where
  | nil
  | term (m : Mon) (a : Int) (rest : Poly)
  deriving BEq

def val (v : Env) : Poly → Int
  | .nil => 0
  | .term m a p => a * monVal v m + val v p

/-- Merge one leading term against the right polynomial. The function
k merges the omitted tail of the left polynomial. -/
private def step (m : Mon) (a : Int) (p : Poly) (k : Poly → Poly) : Poly → Poly
  | .nil => .term m a p
  | .term n b q =>
    match order m n with
    | .lt => .term m a (k (.term n b q))
    | .gt => .term n b (step m a p k q)
    | .eq => if a+b == 0 then k q else .term m (a+b) (k q)

private def plus : Poly → Poly → Poly
  | .nil, q => q
  | .term m a p, q => step m a p (plus p) q

private theorem stepVal (v : Env) (m : Mon) (a : Int) (p : Poly)
    (k : Poly → Poly) (hk : ∀ q, val v (k q) = val v p + val v q) (q : Poly) :
    val v (step m a p k q) = a * monVal v m + val v p + val v q := by
  induction q with
  | nil => simp [step,val]
  | term n b q ih =>
    rw [step]
    cases h : order m n with
    | lt => simp only [val,hk]; omega
    | gt => simp only [val,ih]; omega
    | eq =>
      have e := order_eq h
      subst n
      dsimp only
      split
      · rename_i hz
        have he : (a+b) * monVal v m = 0 := by rw [beq_iff_eq.mp hz,Int.zero_mul]
        rw [Int.add_mul] at he
        rw [hk,val]
        omega
      · simp only [val,hk,Int.add_mul]; omega

private theorem plusVal (v : Env) (p q : Poly) :
    val v (plus p q) = val v p + val v q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | term m a p ih => rw [plus,stepVal _ _ _ _ _ ih,val]

private def scale (m : Mon) (a : Int) : Poly → Poly
  | .nil => .nil
  | .term n b q => .term (timesMon m n) (a*b) (scale m a q)

private theorem scaleVal (v : Env) (m : Mon) (a : Int) (q : Poly) :
    val v (scale m a q) = a * monVal v m * val v q := by
  induction q with
  | nil => simp [scale,val]
  | term n b q ih =>
    rw [scale,val,val,timesVal,ih,Int.mul_add]
    congr 1
    ac_rfl

private def times : Poly → Poly → Poly
  | .nil, _ => .nil
  | .term m a p, q => plus (scale m a q) (times p q)

private theorem mulVal (v : Env) (p q : Poly) :
    val v (times p q) = val v p * val v q := by
  induction p with
  | nil => simp [times,val]
  | term m a p ih => rw [times,plusVal,scaleVal,ih,val,Int.add_mul]

private def power (p : Poly) : Nat → Poly
  | 0 => .term [] 1 .nil
  | n+1 => times p (power p n)

private theorem powVal (v : Env) (p : Poly) (n : Nat) :
    val v (power p n) = val v p ^ n := by
  induction n with
  | zero => simp [power,val,monVal,Int.pow_zero]
  | succ n ih => rw [power,mulVal,ih,Int.pow_succ']

inductive Form where
  | atom (i : Nat)
  | num (n : Int)
  | add (a b : Form)
  | sub (a b : Form)
  | neg (a : Form)
  | mul (a b : Form)
  | pow (a : Form) (n : Nat)

def run (v : Env) : Form → Int
  | .atom i => v.getD i 0
  | .num n => n
  | .add a b => run v a + run v b
  | .sub a b => run v a - run v b
  | .neg a => -(run v a)
  | .mul a b => run v a * run v b
  | .pow a n => run v a ^ n


/-- Binary carries balance long sums automatically. A nonempty bin at
position j contains the normal form of a block of 2^j summands. -/
private abbrev Bins := List (Option Poly)

private def carry (p : Poly) : Bins → Bins
  | [] => [some p]
  | none :: tail => some p :: tail
  | some q :: tail => none :: carry (plus p q) tail

private def finish : Bins → Poly
  | [] => .nil
  | none :: tail => finish tail
  | some p :: tail => plus p (finish tail)

private theorem carryVal (v : Env) (p : Poly) (bs : Bins) :
    val v (finish (carry p bs)) = val v p + val v (finish bs) := by
  induction bs generalizing p with
  | nil => simp only [carry,finish,plusVal]
  | cons z bs ih =>
    cases z with
    | none => rw [carry,finish,finish,plusVal]
    | some q => rw [carry,finish,ih,plusVal,finish,plusVal,Int.add_assoc]

private def accumulate : Form → Bins → Bins
  | .atom i, t => carry (.term [i] 1 .nil) t
  | .num n, t => carry (if n == 0 then .nil else .term [] n .nil) t
  | .add a b, t => accumulate a (accumulate b t)
  | .sub a b, t => accumulate a (carry (scale [] (-1) (finish (accumulate b []))) t)
  | .neg a, t => carry (scale [] (-1) (finish (accumulate a []))) t
  | .mul a b, t => carry (times (finish (accumulate a [])) (finish (accumulate b []))) t
  | .pow a n, t => carry (power (finish (accumulate a [])) n) t

private theorem accumulateVal (v : Env) (a : Form) (bs : Bins) :
    val v (finish (accumulate a bs)) = run v a + val v (finish bs) := by
  induction a generalizing bs with
  | atom i => simp [accumulate,carryVal,val,monVal,run]
  | num n =>
    rw [accumulate,carryVal,run]
    split
    · rename_i h; rw [beq_iff_eq.mp h,val]
    · simp [val,monVal]
  | add a b ia ib => rw [accumulate,ia,ib,run,Int.add_assoc]
  | sub a b ia ib =>
    rw [accumulate,ia,carryVal,scaleVal,ib,run]
    simp [finish,val,monVal,Int.sub_eq_add_neg,Int.add_assoc]
  | neg a ih =>
    rw [accumulate,carryVal,scaleVal,ih,run]
    simp [finish,val,monVal]
  | mul a b ia ib =>
    rw [accumulate,carryVal,mulVal,ia,ib,run]
    simp [finish,val]
  | pow a n ih =>
    rw [accumulate,carryVal,powVal,ih,run]
    simp [finish,val]

def norm (a : Form) := finish (accumulate a [])

theorem correct (v : Env) (a : Form) : val v (norm a) = run v a := by
  rw [norm,accumulateVal]
  simp [finish,val]

theorem sound (v : Env) (a b : Form) (h : norm a = norm b) : run v a = run v b :=
  (correct v a).symm.trans ((congrArg (val v) h).trans (correct v b))

open Lean Meta Elab Tactic

/-- Opaque integer expressions are indexed once in the environment. -/
private def atom (e : Expr) : StateT (Array Expr) MetaM Form := do
  let v ← get
  if let some i := v.idxOf? e then return .atom i
  -- Tactic rewrites can insert different, definitionally equal typeclass
  -- arguments into repeated atoms such as List.sum.
  for i in [:v.size] do
    let old := v[i]!
    if old.getAppFn == e.getAppFn then
      if ← isDefEq old e then return .atom i
  set (v.push e)
  return .atom v.size

private partial def reify (input : Expr) : StateT (Array Expr) MetaM Form := do
  let e := input.consumeMData.headBeta
  if let some n ← getIntValue? e then return .num n
  if let .letE _ _ x body _ := e then return ← reify (body.instantiate1 x)
  let f := e.getAppFn
  if f.isConstOf ``HAdd.hAdd || f.isConstOf ``Int.add || f.isConstOf ``Add.add then
    return .add (← reify e.appFn!.appArg!) (← reify e.appArg!)
  if f.isConstOf ``HSub.hSub || f.isConstOf ``Int.sub || f.isConstOf ``Sub.sub then
    return .sub (← reify e.appFn!.appArg!) (← reify e.appArg!)
  if f.isConstOf ``HMul.hMul || f.isConstOf ``Int.mul || f.isConstOf ``Mul.mul then
    return .mul (← reify e.appFn!.appArg!) (← reify e.appArg!)
  if f.isConstOf ``Neg.neg || f.isConstOf ``Int.neg then
    return .neg (← reify e.appArg!)
  if f.isConstOf ``HPow.hPow || f.isConstOf ``Pow.pow || f.isConstOf ``Int.pow then
    if let some n ← getNatValue? e.appArg! then
      if n ≤ 16 then return .pow (← reify e.appFn!.appArg!) n
  if f.isConstOf ``Int.ofNat || f.isConstOf ``NatCast.natCast then
    if let some n ← getNatValue? e.appArg! then return .num n
  atom e

private def quoteForm : Form → Expr
  | .atom i => mkApp (mkConst ``Form.atom) (mkRawNatLit i)
  | .num n => mkApp (mkConst ``Form.num) (mkIntLit n)
  | .add a b => mkApp2 (mkConst ``Form.add) (quoteForm a) (quoteForm b)
  | .sub a b => mkApp2 (mkConst ``Form.sub) (quoteForm a) (quoteForm b)
  | .neg a => mkApp (mkConst ``Form.neg) (quoteForm a)
  | .mul a b => mkApp2 (mkConst ``Form.mul) (quoteForm a) (quoteForm b)
  | .pow a n => mkApp2 (mkConst ``Form.pow) (quoteForm a) (mkRawNatLit n)

private def preview (n : Nat) (p : Poly) : List (Mon × Int) :=
  match n, p with
  | _, .nil => []
  | 0, _ => []
  | n+1, .term m c q => (m,c) :: preview n q

/-- Prove an integer polynomial identity. Expressions outside the supported
operations are treated as atoms. The tactic uses no local hypotheses. -/
elab "int_ring" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (ty, x, y) := target.consumeMData.eq?
    | throwError "int_ring requires an equality over Int"
  unless ← isDefEq ty (mkConst ``Int) do
    throwError "int_ring requires an equality over Int"
  let (a, v) ← (reify x).run #[]
  let (b, v) ← (reify y).run v
  unless norm a == norm b do
    let residual := preview 10 (norm (.sub a b))
    throwError "int_ring found different polynomial normal forms. Atoms {v}, first nonzero terms {repr residual}"
  let env ← mkListLit (mkConst ``Int) v.toList
  let lhs := quoteForm a
  let rhs := quoteForm b
  let cert ← mkEqRefl (mkApp (mkConst ``norm) lhs)
  let pr := mkApp4 (mkConst ``sound) env lhs rhs cert
  (← getMainGoal).assign pr
  replaceMainGoal []

end Queen75.IntRing
