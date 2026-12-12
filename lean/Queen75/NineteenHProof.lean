import Queen75.NineteenBoard
import Queen75.SquareRadii

/-!
# Checking covers by the second list of nineteen labels

An edge (z,r), with signed coordinate z and positive radius r, requires
one of the two labels z-r and z+r. Pairwise disjoint edges give a lower
bound on the number of distinct labels required. To force a label, remove
that label from every edge before testing disjointness.
-/
namespace Queen75.Nineteen
open Queen75.Radii

inductive HProof
  | leaf
  | block (es : List (Int × Nat))
  | force (v : Int) (es : List (Int × Nat)) (next : HProof)
  | split (z : Int) (r : Nat) (lo hi : HProof)

private def fresh (skip : Option Int) (used : List Int) (x : Int) : Bool :=
  skip == some x || !used.contains x

private def disjointEdges (zs rs : List Nat) (skip : Option Int) (used : List Int) :
    List (Int × Nat) → Bool
  | [] => true
  | (z,r)::es =>
    zs.contains z.natAbs && rs.contains r &&
    fresh skip used (z-r) && fresh skip used (z+r) &&
    disjointEdges zs rs skip ((z-r)::(z+r)::used) es

def HProof.check (zs rs : List Nat) (finish : List Int → Bool) (hs : List Int) :
    HProof → Bool
  | .leaf => finish hs
  | .block es => 19 < hs.length + es.length && disjointEdges zs rs none hs es
  | .force v es next =>
    !hs.contains v && 19 < hs.length + es.length &&
    disjointEdges zs rs (some v) hs es && next.check zs rs finish (v::hs)
  | .split z r lo hi =>
    zs.contains z.natAbs && rs.contains r &&
    !hs.contains (z-r) && !hs.contains (z+r) &&
    lo.check zs rs finish ((z-r)::hs) && hi.check zs rs finish ((z+r)::hs)

variable {Z T R K H : List Int} {p : Int} {zs rs : List Nat}

private theorem edge_hit (g : Grid Z T R K H p)
    (pz : Z.Perm (signs zs)) (pr : R.Perm (signs rs))
    {z : Int} {r : Nat} (az : z.natAbs ∈ zs) (ar : r ∈ rs) :
    z-r ∈ H ∨ z+r ∈ H := by
  exact g.zr r (pr.symm.subset (mem_signs.mpr ⟨r,ar,Or.inl rfl⟩))
    z (pz.symm.subset (mem_signs.mpr ⟨_,az,Int.natAbs_eq _⟩))

private theorem count_edges (g : Grid Z T R K H p)
    (pz : Z.Perm (signs zs)) (pr : R.Perm (signs rs))
    {skip : Option Int} (avoids : ∀ x ∈ H, skip ≠ some x)
    {es : List (Int × Nat)} {hs used : List Int}
    (nd : hs.Nodup) (sub : hs ⊆ H) (hold : hs ⊆ used)
    (ok : disjointEdges zs rs skip used es = true) :
    hs.length + es.length ≤ 19 := by
  induction es generalizing hs used with
  | nil =>
    have := size_subset nd sub
    rw [g.lh] at this
    exact this
  | cons e es ih =>
    obtain ⟨z,r⟩ := e
    simp only [disjointEdges,Bool.and_eq_true,List.contains_iff] at ok
    obtain ⟨⟨⟨⟨az,ar⟩,fm⟩,fp⟩,step⟩ := ok
    have e : ∃ x ∈ H, (x = z-r ∨ x = z+r) ∧ fresh skip used x = true := by
      rcases edge_hit g pz pr az ar with h|h
      · exact ⟨_,h,.inl rfl,fm⟩
      · exact ⟨_,h,.inr rfl,fp⟩
    obtain ⟨x,hx,hp,hf⟩ := e
    have nx : x ∉ used := by
      intro mem
      simp [fresh,mem,avoids x hx] at hf
    have nd' := List.nodup_cons.mpr ⟨fun m => nx (hold m),nd⟩
    have sub' : x::hs ⊆ H := List.cons_subset.mpr ⟨hx,sub⟩
    have hold' : x::hs ⊆ (z-r)::(z+r)::used := by
      intro i hi
      rcases List.mem_cons.mp hi with eq|hm
      · subst i
        simp only [List.mem_cons]
        exact hp.imp_right Or.inl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hold hm))
    have := ih nd' sub' hold' step
    rw [List.length_cons] at this ⊢
    omega

private theorem ListNotContains {l : List Int} {v : Int} :
    l.contains v = false ↔ v ∉ l := by simp

/-- A checked tree rules out a grid if each leaf contradicts the given
arithmetic test on the selected distinct labels. -/
theorem Grid.rejectH (g : Grid Z T R K H p) (pz : Z.Perm (signs zs))
    (pr : R.Perm (signs rs))
    {finish : List Int → Bool}
    (fin : ∀ hs : List Int, hs.Nodup → hs ⊆ H → finish hs = true → False)
    {cert : HProof} (ok : HProof.check zs rs finish [] cert = true) : False := by
  suffices h : ∀ hs : List Int, hs.Nodup → hs ⊆ H →
      cert.check zs rs finish hs = true → False from
    h [] .nil (List.nil_subset _) ok
  clear ok
  induction cert with
  | leaf => exact fin
  | block es =>
    intro hs nd sub ok
    simp only [HProof.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have n := count_edges g pz pr (by simp) nd sub (List.Subset.refl _) ok.2
    exact Nat.not_lt.mpr n ok.1
  | force v es next ih =>
    intro hs nd sub ok
    simp only [HProof.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      ListNotContains] at ok
    obtain ⟨⟨⟨hv,lt⟩,hd⟩,hn⟩ := ok
    have mem : v ∈ H := by
      apply Classical.byContradiction
      intro no
      have avoid : ∀ x ∈ H, some v ≠ some x := by
        intro x hx eq
        exact no ((Option.some.inj eq).symm ▸ hx)
      exact Nat.not_lt.mpr (count_edges g pz pr avoid nd sub (List.Subset.refl _) hd) lt
    exact ih _ (List.nodup_cons.mpr ⟨hv,nd⟩) (List.cons_subset.mpr ⟨mem,sub⟩) hn
  | split z r lo hi il ir =>
    intro hs nd sub ok
    simp only [HProof.check,Bool.and_eq_true,List.contains_iff,Bool.not_eq_true',
      ListNotContains] at ok
    obtain ⟨⟨⟨⟨⟨az,ar⟩,nm⟩,np⟩,l⟩,u⟩ := ok
    rcases edge_hit g pz pr az ar with h|h
    · exact il _ (List.nodup_cons.mpr ⟨nm,nd⟩) (List.cons_subset.mpr ⟨h,sub⟩) l
    · exact ir _ (List.nodup_cons.mpr ⟨np,nd⟩) (List.cons_subset.mpr ⟨h,sub⟩) u

end Queen75.Nineteen
