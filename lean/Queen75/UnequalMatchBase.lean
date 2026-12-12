import Queen75.UnequalSurvivors

/-!
# Matching certificates for the two large parts in IV.3

Each certificate supplies 21 points of the product. All differences
are distinct and all sums are distinct. At least 21 labels would be
needed to cover those points. Empty certificates are allowed only
for pairs in the list of survivors.
-/
namespace Queen75.Unequal.Matching
open Queen75.ZI Queen75.Large.Central

abbrev Product := List Int × List Int
abbrev Witness := List (Int × Int)

/-- Each certificate is packed using one base-10000 digit for each point.
The two coordinates of a point are offset by 20 to be nonnegative. -/
def decode : Nat → Nat → Witness
  | 0, _ => []
  | n+1, z => ((z % 100 : Nat) - (20:Int), ((z / 100) % 100 : Nat) - (20:Int)) ::
      decode n (z / 10000)

def unpack (z : Nat) : Witness := if z = 0 then [] else decode 21 z

def unique : List Int → Bool
  | [] => true
  | z::zs => !zs.contains z && unique zs

def valid (x y : List Int) (es : Witness) : Bool :=
  es.length == 21 && unique (es.map diff) && unique (es.map add) &&
    es.all (fun e => x.contains e.1 && y.contains e.2)

def audit : List Product → List Witness → Bool
  | [], [] => true
  | (x,y)::ps, []::cs => survivors.contains (x,y) && audit ps cs
  | (x,y)::ps, (e::es)::cs => valid x y (e::es) && audit ps cs
  | _, _ => false

private theorem no_repeat {l : List Int} (h : unique l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    rw [unique,Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
    intro hm
    have := h.1
    rw [List.contains_iff_mem.mpr hm] at this
    contradiction

private theorem impossible {x y d s : List Int} {es : Witness}
    (c : Cover x y d s) (bud : d.length+s.length ≤ 20) (ok : valid x y es=true) : False := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨n,a⟩,b⟩,m⟩ := ok
  have := match_bound (f:=d) (g:=s) (no_repeat a) (no_repeat b)
    (fun e he => c _ (m _ he).1 _ (m _ he).2)
  omega

def Good (ps : List Product) : Prop :=
  ∀ ⦃x y d s : List Int⦄, (x,y) ∈ ps → Cover x y d s →
    d.length+s.length ≤ 20 → (x,y) ∈ survivors

theorem certified {ps : List Product} {cs : List Witness} (ok : audit ps cs=true) :
    Good ps := by
  intro x y d s h c bud
  induction ps generalizing cs with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    cases cs with
    | nil => contradiction
    | cons es cs =>
      cases es with
      | nil =>
        rw [audit,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp h with e|m
        · rw [e]; exact List.contains_iff_mem.mp ok.1
        · exact ih ok.2 m
      | cons e es =>
        rw [audit,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp h with a|m
        · cases a
          exact (impossible c bud ok.1).elim
        · exact ih ok.2 m

theorem join (ps : List Product) (n : Nat) (p : Good (ps.take n)) (q : Good (ps.drop n)) :
    Good ps := by
  intro x y d s h c bud
  rw [← List.take_append_drop n ps] at h
  exact (List.mem_append.mp h).elim (fun m => p m c bud) (fun m => q m c bud)

end Queen75.Unequal.Matching
