import Queen75.FourthABCExtra

/-!
# Both signs in the unequal branches

When the two extreme radii differ by two, a whole residue class can
be forced into eight consecutive odd radii. Its eight distinct entries
then include the other sign of the shorter extreme.
-/
namespace Queen75.FourthLP.Restricted
open Queen75.Large

def Enough (ts : List Int) := ∀ t : Int, t%2=1 →
  8 ≤ (ts.filter (fun z => z%4 == t%4)).length

def Residues (m n e f g h : Int) : Prop :=
  (m=n ∧ e%4=0 ∧ f%4=0 ∧ g%4=2 ∧ h%4=2) ∨
  (m= -n ∧ e%4=2 ∧ f%4=2 ∧ g%4=0 ∧ h%4=0)

def orient (m x : Int) := if m<0 then -x else x

private theorem other_sign {a : Nat} {rs : List Int} {x y : Int}
    (rr : Range a rs) (v : Top rs y) (many : Enough rs)
    (high : ∀ z ∈ rs, z%4=(-y)%4 → x.natAbs ≤ z.natAbs+16)
    (gap : x.natAbs=y.natAbs+2) : Top rs (-y) := by
  refine ⟨?_, fun r hr => by simpa using v.bound r hr⟩
  apply Classical.byContradiction
  intro bad
  have odd := (rr.bound _ v.mem).1
  let us := rs.filter (fun z => z%4 == (-y)%4)
  let val (i : Nat) : Int := y.natAbs - 2*(i:Int) - 2
  let w (i : Nat) := if val i %4 = (-y)%4 then val i else -val i
  have sub : us ⊆ (List.range 7).map w := by
    intro z hz
    obtain ⟨mem,c⟩ := List.mem_filter.mp hz
    have mod := beq_iff_eq.mp c
    have lo := high z mem mod
    have hi := v.bound z mem
    have nz : z≠-y := by rintro rfl; exact bad mem
    let i := (y.natAbs-z.natAbs-2)/2
    have hi' : i < 7 := by unfold i; omega
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr hi',?_⟩
    have vi : val i = (z.natAbs:Int) := by unfold val i; omega
    unfold w
    rw [vi]
    split <;> omega
  have u : us.Nodup := rr.nd.sublist List.filter_sublist
  have lo : 8 ≤ us.length := many _ (by omega)
  have hi := size_subset u sub
  rw [List.length_map,List.length_range] at hi
  omega

theorem both_two {a : Nat} {ts rs d s : List Int} {m n x y e f g h : Int}
    (rt : Range a ts) (rr : Range a rs) (tx : Top ts x) (ty : Top rs y)
    (lt : Enough ts) (lr : Enough rs)
    (cov : ZI.Cover ts rs d s) (pd : d.Perm (kernelLabels ++ [e,f]))
    (ps : s.Perm (kernelLabels ++ [g,h])) (nz : n≠0)
    (res : Residues m n e f g h) (agree : orient m x %4 = orient n y %4) :
    (x.natAbs=y.natAbs+2 → Top rs (-y)) ∧ (y.natAbs=x.natAbs+2 → Top ts (-x)) := by
  have band : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  have outside (t : Int) (ht : t ∈ ts) (r : Int) (hr : r ∈ rs) :
      (t.natAbs ≤ r.natAbs+16 ∧ r.natAbs ≤ t.natAbs+16) ∨
      r-t=e ∨ r-t=f ∨ r+t=g ∨ r+t=h := by
    rcases cov t ht r hr with d|s
    · rcases List.mem_append.mp (pd.subset d) with u|u
      · have := band _ u; omega
      · simp at u; omega
    · rcases List.mem_append.mp (ps.subset s) with u|u
      · have := band _ u; omega
      · simp at u; omega
  have hx := (rt.bound _ tx.mem).1
  have hy := (rr.bound _ ty.mem).1
  unfold Residues at res
  unfold orient at agree
  constructor
  · apply other_sign rr ty lr
    intro r hr cr
    have := outside _ tx.mem _ hr
    split at agree <;> split at agree <;> omega
  · apply other_sign rt tx lt
    intro t ht ct
    have := outside _ ht _ ty.mem
    split at agree <;> split at agree <;> omega

end Queen75.FourthLP.Restricted
