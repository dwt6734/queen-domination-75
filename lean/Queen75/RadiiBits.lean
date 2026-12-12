import Queen75.RadiiData

/-!
# A packed truth table for the tight square

We use bit i of a natural number for assignment i. Variables are indexed by
a list of candidate radii. The leading radius corresponds to the highest bit
of the assignment. All bit operations reduce in the Lean kernel.
-/
namespace Queen75.Radii

def full (n : Nat) := 2^(2^n)-1

def code : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | x::xs, p => if p x then code xs p + 2^xs.length else code xs p

def bit : List Nat → Nat → Nat
  | [], _ => 0
  | y::ys, x =>
    if x == y then full ys.length <<< (2^ys.length) else
    let t := bit ys x
    t ||| (t <<< (2^ys.length))

def negBit (xs : List Nat) (x : Nat) := full xs.length ^^^ bit xs x

def weight : Nat → Nat → Nat
  | 0, k => if k == 0 then 1 else 0
  | n+1, k =>
    weight n k ||| (if k == 0 then 0 else weight n (k-1) <<< (2^n))

def both (init : Nat) (xs : List Nat) (p : Nat → Nat → Nat) : Nat :=
  xs.foldr (fun x r => xs.foldr (fun y t =>
    if y < x then p x y &&& t else t) r) init

def outside (A k : Nat) := A-k + (k-A)

def stage1 (A : Nat) (xs : List Nat) : Nat :=
  both (weight xs.length 9) xs fun x y =>
    negBit xs x ||| negBit xs y ||| bit xs (outside A (x-y)) ||| bit xs (outside A (x+y))

def labelBit (A : Nat) (ys : List Nat) (k : Nat) : Nat :=
  if A < k then bit ys (k-A)
  else if (A-k) ∈ ys then negBit ys (A-k) else 0

def stage2 (A : Nat) (ys : List Nat) : Nat :=
  both (full ys.length) ys fun x y => labelBit A ys (x-y) ||| labelBit A ys (x+y)

def domain (A : Nat) : List Nat :=
  (List.range ((A-1)/2)).map (fun i => 2*i+2-A%2)

def encode {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldr (fun l r => (1 <<< f l) ||| r) 0

def index (A : Nat) (ys : List Nat) := code (domain A) ys.contains
def indexK (A : Nat) (ys ks : List Nat) := code ys (fun y => ks.contains (A+y))


theorem code_lt (xs : List Nat) (p : Nat → Bool) : code xs p < 2^xs.length := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ,code]
    split <;> omega

theorem full_bit (xs : List Nat) (p : Nat → Bool) :
    (full xs.length).testBit (code xs p) = true := by
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code_lt ..)

private theorem bit_high (xs : List Nat) (x i : Nat) (hi : 2^xs.length ≤ i) :
    (bit xs x).testBit i = false := by
  induction xs generalizing i with
  | nil => simp [bit]
  | cons y ys ih =>
    rw [List.length_cons,Nat.pow_succ] at hi
    have h1 : 2^ys.length ≤ i := by omega
    have h2 : 2^ys.length ≤ i-2^ys.length := by omega
    rw [bit]
    split
    · simp [Nat.testBit_shiftLeft,full,Nat.not_lt.mpr h2]
    · simp [Nat.testBit_shiftLeft,ih _ h1,ih _ h2]

theorem bit_spec {xs : List Nat} {x : Nat} (hx : x ∈ xs) (p : Nat → Bool) :
    (bit xs x).testBit (code xs p) = p x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hl := code_lt ys p
    rw [bit,code]
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      split
      · rename_i hp
        rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel,full_bit,hp]
        simp
      · rename_i hp
        simp [Nat.testBit_shiftLeft,Nat.not_le.mpr hl,hp]
    · rename_i ne
      have hh := ih ((List.mem_cons.mp hx).resolve_left (fun he => ne (beq_iff_eq.mpr he)))
      split
      · rw [Nat.testBit_or,bit_high _ _ _ (by omega),Nat.testBit_shiftLeft,
            Nat.add_sub_cancel,hh]
        simp
      · simp [Nat.testBit_shiftLeft,Nat.not_le.mpr hl,hh]

theorem negBit_spec {xs : List Nat} {x : Nat} (hx : x ∈ xs) (p : Nat → Bool) :
    (negBit xs x).testBit (code xs p) = !p x := by
  rw [negBit,Nat.testBit_xor,full_bit,bit_spec hx,Bool.true_xor]

theorem weight_spec (xs : List Nat) (p : Nat → Bool) :
    (weight xs.length (xs.filter p).length).testBit (code xs p) = true := by
  induction xs with
  | nil => simp [code,weight]
  | cons x xs ih =>
    rw [List.length_cons,code,List.filter_cons]
    split
    · simp [weight,Nat.testBit_shiftLeft,ih]
    · rw [weight,Nat.testBit_or,Bool.or_eq_true]
      exact .inl ih

theorem both_spec {init i : Nat} {xs : List Nat} {p : Nat → Nat → Nat}
    (hi : init.testBit i = true)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, y < x → (p x y).testBit i = true) :
    (both init xs p).testBit i = true := by
  suffices ∀ zs : List Nat, zs ⊆ xs →
      (zs.foldr (fun x r => xs.foldr (fun y t =>
        if y < x then p x y &&& t else t) r) init).testBit i = true from
    this xs (List.Subset.refl _)
  intro zs
  induction zs with
  | nil => exact fun _ => hi
  | cons z zs ih =>
    intro sub
    rw [List.foldr_cons]
    have hz := sub List.mem_cons_self
    have hl := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
    suffices ∀ (r : Nat), r.testBit i = true → ∀ ts : List Nat, ts ⊆ xs →
        (ts.foldr (fun y t => if y < z then p z y &&& t else t) r).testBit i = true from
      this _ hl xs (List.Subset.refl _)
    intro r hr ts
    induction ts with
    | nil => exact fun _ => hr
    | cons t ts it =>
      intro sb
      have hp := it (fun _ hm => sb (List.mem_cons_of_mem _ hm))
      rw [List.foldr_cons]
      split
      · rename_i lt
        rw [Nat.testBit_and,h z hz t (sb List.mem_cons_self) lt,hp]
        rfl
      · exact hp

theorem decode {α : Type} {ls : List α} {f : α → Nat} {i : Nat}
    (h : (encode ls f).testBit i = true) : ∃ l ∈ ls, f l = i := by
  induction ls with
  | nil => simp [encode] at h
  | cons l ls ih =>
    change ((1 <<< f l) ||| encode ls f).testBit i = true at h
    rw [Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with eq|h
    · exact ⟨l,List.mem_cons_self,of_decide_eq_true eq⟩
    · obtain ⟨k,hk,eq⟩ := ih h
      exact ⟨k,List.mem_cons_of_mem _ hk,eq⟩

end Queen75.Radii
