import Queen75.UnequalLabelDefs
import Queen75.UnequalMatchBase

/-!
# IV.3. Forcing central labels by exceeding the opposite capacity

For a proposal z in one direction, the certificate supplies one more
label than the opposite capacity. Each such label must be either
already established or adjacent to z at some grid point. If z were
absent these distinct labels would all have to be present.
-/
namespace Queen75.Unequal.Forcing
open Queen75.ZI

abbrev Step := Bool × Int × List Int
abbrev Axes := List Int × List Int × List Int × List Int

def cell (r u : List Int) (d s : Int) : Bool :=
  let a := (s-d)/2
  let b := (s+d)/2
  b-a == d && b+a == s && r.contains a && u.contains b

def hit (p : Axes) (d s : Int) : Bool :=
  cell p.1 p.2.1 d s || cell p.2.2.1 p.2.2.2 d s

def Hits (p : Axes) (d s : List Int) : Prop :=
  Cover p.1 p.2.1 d s ∧ Cover p.2.2.1 p.2.2.2 d s

def entries (L : List Step) (t : Bool) : List Int :=
  (L.filter (fun e => e.1 == t)).map (fun e => e.2.1)

def check (p : Axes) (a b : Nat) : List Step → Bool
  | [] => true
  | (t,z,ws) :: tail =>
    let cap := if t then a else b
    let prev := entries tail (!t)
    decide (cap < ws.length) && Matching.unique ws &&
    ws.all (fun i => prev.contains i || if t then hit p i z else hit p z i) &&
    check p a b tail

/-- The order of the entries is opposite to the order of deduction.
Each step is one base-10^27 digit. It encodes the proposed label and
direction, then up to twelve opposite labels. All labels are shifted
by 50 and stored in two decimal places. -/
def unpack : Nat → Nat → List Int
  | 0, _ => []
  | n+1, z => ((z%100 : Nat) - (50:Int)) :: unpack n (z/100)

def decode (a b : Nat) : Nat → Nat → List Step
  | 0, _ => []
  | n+1, z =>
    let t := z / 100 % 10 == 1
    (t,(z % 100 : Nat) - (50:Int),unpack ((if t then a else b)+1) (z/1000)) ::
      decode a b n (z / 1000000000000000000000000000)

variable {r u d s : List Int} {p : Axes} {a b : Nat} {L : List Step} {z w : Int}

theorem cell_ok (c : Cover r u d s) (ok : cell r u z w = true) : z ∈ d ∨ w ∈ s := by
  simp only [cell,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨hd,hs⟩,l⟩,k⟩ := ok
  have := c _ l _ k
  rwa [hd,hs] at this

theorem hit_ok (c : Hits p d s) (ok : hit p z w = true) : z ∈ d ∨ w ∈ s :=
  (Bool.or_eq_true _ _ |>.mp ok).elim (cell_ok c.1) (cell_ok c.2)

theorem nodup {l : List Int} (h : Matching.unique l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    rw [Matching.unique,Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
    intro hm
    have := h.1
    rw [List.contains_iff_mem.mpr hm] at this
    contradiction

theorem sound (c : Hits p d s) (dl : d.length = a) (sl : s.length = b)
    (ok : check p a b L = true) : entries L false ⊆ d ∧ entries L true ⊆ s := by
  induction L with
  | nil => simp [entries]
  | cons zt L ih =>
    obtain ⟨t,z,ws⟩ := zt
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨gt,nd⟩,all⟩,prev⟩ := ok
    have ⟨left,right⟩ := ih prev
    cases t with
    | false =>
      have mem : z ∈ d := by
        apply Classical.byContradiction
        intro miss
        have incl : ws ⊆ s := by
          intro i hi
          exact (all i hi).elim (fun e => right e) (fun e => (hit_ok c e).resolve_left miss)
        have := size_subset (nodup nd) incl
        simp only [Bool.false_eq_true,↓reduceIte] at gt
        omega
      simpa [entries] using And.intro (List.cons_subset.mpr ⟨mem,left⟩) right
    | true =>
      have mem : z ∈ s := by
        apply Classical.byContradiction
        intro miss
        have incl : ws ⊆ d := by
          intro i hi
          exact (all i hi).elim (fun e => left e) (fun e => (hit_ok c e).resolve_right miss)
        have := size_subset (nodup nd) incl
        simp only [↓reduceIte] at gt
        omega
      simpa [entries] using And.intro left (List.cons_subset.mpr ⟨mem,right⟩)

end Queen75.Unequal.Forcing
