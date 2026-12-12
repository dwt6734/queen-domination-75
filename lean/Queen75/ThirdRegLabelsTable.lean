import Queen75.ThirdRegLabelsCore

/-!
# Part III. The symmetric completions on ten odd radii

The installed radii theorem classifies every symmetric square.
For A = 19 it is enough to check the separation between two labels
of opposite residues modulo four. For the other nine radii we read
off the fixed core and the only possible outliers.
-/
namespace Queen75.Third.OddSquare
open Queen75.Imbalance Queen75.ZI Queen75.Radii

def low (k : List Int) := k.all (fun d => k.all (fun s =>
  decide ((s-d)%4=2 → -34 ≤ s-d ∧ s-d ≤ 34)))

def high (A : Int) (k : List Int) :=
  core.all k.contains && k.all (fun t =>
    decide ((-18≤t ∧ t≤18) ∨ t=2*A-18 ∨ t=18-2*A))

private def check (A : Int) :=
  table.all fun v =>
    !(fullChain A 1).all (signs v.1).contains ||
      (if A=19 then low (0::signs v.2) else high A (0::signs v.2))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private theorem checked : [19,21,23,25,27,29,31,33,35,37].all check=true := by
  decide +kernel

def Limited (K : List Int) : Prop :=
  ∀ d ∈ K, ∀ s ∈ K, (s-d)%4=2 → -34 ≤ s-d ∧ s-d ≤ 34

def RegularShape (A : Int) (K : List Int) : Prop :=
  core ⊆ K ∧ ∀ t ∈ K, InFrame A t

theorem read_table {A : Int} {Z K : List Int}
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1) (px : Z.Perm (fullChain A 1))
    (nz : Z.Nodup) (lz : Z.length=20) (sz : Symmetric Z)
    (bz : ∀ z ∈ Z, -37 ≤ z ∧ z ≤ 37) (pz : ∀ z ∈ Z, z%2=1)
    (lk : K.length=19) (sk : Symmetric K) (pk : ∀ k ∈ K, k%2=0)
    (c : Cover Z Z K K) :
    (A=19 → Limited K) ∧ (21≤A → RegularShape A K) := by
  have nk := (labels_nodup nz nz (by omega) (by omega) c (by omega)).1
  obtain ⟨xs,ks,t,p,r⟩ := reduce_square nz nk lz lk sz sk bz
    (fun x hx y hy => (pz _ hx).trans (pz _ hy).symm) pk c
  have m : A ∈ [19,21,23,25,27,29,31,33,35,37] := by simp; omega
  have q : check A=true := List.all_eq_true.mp checked _ m
  have f := List.all_eq_true.mp q _ (classified.mp t)
  have a : (fullChain A 1).all (signs xs).contains=true :=
    List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr (p.subset (px.symm.subset hx)))
  simp only [a,Bool.not_true,Bool.false_or] at f
  constructor
  · intro e
    rw [if_pos e] at f
    intro d hd s hs
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp f _ (r.subset hd)) _ (r.subset hs))
  · intro e
    rw [if_neg (by omega)] at f
    obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp f
    refine ⟨fun t ht => r.symm.subset (List.contains_iff_mem.mp (List.all_eq_true.mp m _ ht)),?_⟩
    intro t ht
    unfold InFrame
    exact of_decide_eq_true (List.all_eq_true.mp n _ (r.subset ht))

end Queen75.Third.OddSquare
