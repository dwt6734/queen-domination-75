import Queen75.DoubleBoard
import Queen75.DoubleRadii

/-!
# Transposition and the short lists on a centred grid

Transposition negates the second colour's difference labels and
preserves its sum labels. This lets the largest magnitude be placed on
the first small axis without losing either cross-rectangle condition.
-/
namespace Queen75.Double
open Queen75.Radii

variable {Z T R K D S : List Int} {p : Int} {ks : List Nat} {M : Nat}

theorem transpose_cover (cov : ZI.Cover T R D S) :
    ZI.Cover R T (D.map Neg.neg) S := by
  intro r hr t ht
  rcases cov _ ht _ hr with hd|hs
  · exact Or.inl (List.mem_map.mpr ⟨_,hd,by omega⟩)
  · right
    rw [Int.add_comm]
    exact hs

theorem Grid.swap (g : Grid Z T R K D S p) :
    Grid Z R T K (D.map Neg.neg) S p := by
  refine ⟨g.lp,g.lz,g.lr,g.lt,g.lk,by rw [List.length_map,g.ld],g.ls,
    g.nz,g.nr,g.nt,g.nk,g.sz,g.sk,g.zz0,g.kk0,g.pz,g.pr,g.pt,g.pk,?_,g.ps,
    g.bz,g.br,g.bt,g.bk,g.zz,swap_cover g.sk g.tr,
    transpose_cover g.zr,transpose_cover g.tz,g.diamR,g.diamT⟩
  intro d hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  have := g.pd _ ha
  omega

/-- Direct case split for use with any criterion on oriented grids. -/
theorem Grid.orient (g : Grid Z T R K D S p) :
    (∃ M, Top T R M ∧ Grid Z T R K D S p) ∨
    (∃ M, Top R T M ∧ Grid Z R T K (D.map Neg.neg) S p) := by
  rcases Double.orient g.lt g.lr g.sk g.tr with ⟨m,top,_⟩|⟨m,top,_⟩
  · exact .inl ⟨m,top,g⟩
  · exact .inr ⟨m,top,g.swap⟩

theorem Grid.ksLength (g : Grid Z T R K D S p) (pk : K.Perm (0 :: signs ks)) :
    ks.length = 9 := by
  have h := pk.length_eq
  simp only [g.lk,List.length_cons,signs,List.length_append,List.length_map] at h
  omega

/-- The bound from the occupied frame also applies to every candidate
of the first small axis, since all of them lie below the attained maximum. -/
theorem Grid.radius (g : Grid Z T R K D S p) (pk : K.Perm (0 :: signs ks))
    (mx : Top T R M) :
    16 ≤ M ∧ M ≤ 55 ∧ (M:Int)%2 = 1-p ∧ (∀ z ∈ Z, z.natAbs + M ≤ 74) ∧
    ∃ rs ∈ (Nineteen.C M ks :: (Nineteen.C M ks).map (Nineteen.C M ks).erase),
      R ⊆ signs rs ∧ T ⊆ signs (Nineteen.U M ks rs) ∧ rs.Nodup ∧ 9 ≤ rs.length ∧
      (∀ r ∈ rs, r ≤ M ∧ r%2 = M%2) ∧
      (∀ r ∈ rs, ∃ y ∈ R, y.natAbs = r) ∧
      M ∈ Nineteen.U M ks rs ∧ 9 ≤ (Nineteen.U M ks rs).length := by
  obtain ⟨lo,pm,rs,mem,sr,st,nr,lr,hit,m,l⟩ :=
    Double.radius g.nt g.nr g.lt g.lr g.pt pk (g.ksLength pk) g.tr mx
  obtain ⟨x,hx,eq⟩ := mx.1
  have := g.bt x hx
  refine ⟨lo,by omega,pm,?_,rs,mem,sr,st,nr,lr,?_,hit,m,l⟩
  · intro z hz
    have := g.diamT _ hz _ hx
    omega
  · intro r hr
    obtain ⟨y,hy,rfl⟩ := hit _ hr
    have := g.pr y hy
    exact ⟨mx.2.2 _ hy,by omega⟩

end Queen75.Double
