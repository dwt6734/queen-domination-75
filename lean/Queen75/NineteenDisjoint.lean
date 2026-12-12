import Queen75.NineteenBoard
import Queen75.SquareRadii

/-!
# A matching obstruction for the second colour

Ten radius pairs with disjoint possible label magnitudes impose twenty
disjoint covering conditions, counting both signs of the column. A mask
remembers all magnitudes previously used by the certificate.
-/
namespace Queen75.Nineteen
open Queen75.Radii

private def radiusMask : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| radiusMask xs

private def pass (zm rm : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (z,r) :: pairs, used =>
    let d := (z-r)+(r-z)
    let s := z+r
    zm.testBit z && rm.testBit r && z != r && d != s &&
      !used.testBit d && !used.testBit s &&
      pass zm rm pairs (used ||| 2^d ||| 2^s)

def guardPairs (zs rs : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.length == 10 && pass (radiusMask zs) (radiusMask rs) pairs 0

variable {Z T R K H : List Int} {p : Int} {zs rs : List Nat}

private theorem bit_mem (xs : List Nat) (n : Nat) :
    (radiusMask xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [radiusMask]
  | cons x xs ih => simp [radiusMask,Nat.testBit_two_pow,ih,show x=n ↔ n=x from eq_comm]

private theorem hit_pair (g : Grid Z T R K H p) (pz : Z.Perm (signs zs))
    (pr : R.Perm (signs rs)) {z r : Nat}
    (hz : z ∈ zs) (hr : r ∈ rs) (ne : z ≠ r) (ds : z-r+(r-z) ≠ z+r) :
    ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧
      (u.natAbs = z-r+(r-z) ∨ u.natAbs = z+r) ∧
      (v.natAbs = z-r+(r-z) ∨ v.natAbs = z+r) := by
  have yr : (r:Int) ∈ R := pr.symm.subset (mem_signs.mpr ⟨r,hr,.inl rfl⟩)
  have xp : (z:Int) ∈ Z := pz.symm.subset (mem_signs.mpr ⟨z,hz,.inl rfl⟩)
  have xn : -(z:Int) ∈ Z := g.sz _ xp
  rcases g.zr _ yr _ xp with u|u <;> rcases g.zr _ yr _ xn with v|v <;>
    exact ⟨_,u,_,v,by omega⟩

private theorem mask_disjoint {used d s : Nat} {x : Int}
    (hx : (used ||| 2^d ||| 2^s).testBit x.natAbs = false) :
    used.testBit x.natAbs = false ∧ x.natAbs ≠ d ∧ x.natAbs ≠ s := by
  simp [Nat.testBit_two_pow] at hx
  exact ⟨hx.1.1,Ne.symm hx.1.2,Ne.symm hx.2⟩

private theorem collect (g : Grid Z T R K H p) (pz : Z.Perm (signs zs)) (pr : R.Perm (signs rs))
    (pairs : List (Nat × Nat)) (used : Nat)
    (test : pass (radiusMask zs) (radiusMask rs) pairs used = true) :
    ∃ ws : List Int, ws ⊆ H ∧ ws.Nodup ∧ ws.length = 2*pairs.length ∧
      ∀ x ∈ ws, used.testBit x.natAbs = false := by
  induction pairs generalizing used with
  | nil => exact ⟨[],by simp⟩
  | cons zr pairs ih =>
    obtain ⟨z,r⟩ := zr
    simp only [pass,Bool.and_eq_true,bit_mem,bne_iff_ne,Bool.not_eq_true'] at test
    obtain ⟨⟨⟨⟨⟨⟨hz,hr⟩,ne⟩,ds⟩,hd⟩,hs⟩,tail⟩ := test
    obtain ⟨u,hu,v,hv,uv,au,av⟩ := hit_pair g pz pr hz hr ne ds
    obtain ⟨ws,sub,nd,len,away⟩ := ih _ tail
    have old (x : Int) (hx : x ∈ ws) := mask_disjoint (away x hx)
    refine ⟨u::v::ws,?_,?_,by simp only [List.length_cons]; omega,?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hm
      · exact hu
      · exact hv
      · exact sub hm
    · rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
      have un : u ∉ ws := by intro e; have := old _ e; omega
      have vn : v ∉ ws := by intro e; have := old _ e; omega
      exact ⟨fun e => un (e.resolve_left uv),vn,nd⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hm
      · rcases au with e|e <;> rwa [e]
      · rcases av with e|e <;> rwa [e]
      · exact (old x hm).1

/-- The certified pairs require at least twenty odd labels. -/
theorem Grid.reject (g : Grid Z T R K H p) (pz : Z.Perm (signs zs)) (pr : R.Perm (signs rs))
    (pairs : List (Nat × Nat)) (test : guardPairs zs rs pairs = true) : False := by
  obtain ⟨len,ok⟩ := Bool.and_eq_true_iff.mp test
  have len' : pairs.length = 10 := beq_iff_eq.mp len
  obtain ⟨ws,sub,nd,lw,_⟩ := collect g pz pr pairs 0 ok
  have le := size_subset nd sub
  have := g.lh
  omega

end Queen75.Nineteen
