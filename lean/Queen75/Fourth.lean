import Queen75.SmallFront

/-!
# Completing the short axes in the last two equal-count cases

The lengths are all counted with multiplicity on the diagonal side.
A short axis away from the origin gains at least one entry on adjoining
its reflection. Equality in the perimeter bound then identifies the two
completed axes. This argument uses neither the moment tests nor a search.
-/

namespace Queen75.Large
open Queen75.Four Queen75.ZI Queen75.Imbalance

private theorem flip {r u l : List Int} (cov : Cover r u l l) (sym : Symmetric l) :
    Cover u r l l := by
  intro y hy x hx
  rcases cov x hx y hy with d|s
  · left
    rw [← Int.neg_sub]
    exact sym _ d
  · exact .inr (by rwa [Int.add_comm])

private theorem incl (l : List Int) : l ⊆ mirror l :=
  fun _ h => mem_mirror.mpr (.inl h)

private theorem mirror_nd (l : List Int) : (mirror l).Nodup := nd_distinct _

private theorem widen {x : List Int} (nx : x.Nodup) (lx : x.length = 9) (zx : 0 ∉ x) :
    10 ≤ (mirror x).length := by
  have nz : 0 ∉ mirror x := by simpa [mem_mirror] using zx
  have e := symmetric_even (mirror_nd _) (mirror_symm _) nz
  have b := Even.size nx (incl x)
  omega

/-- The unpaired point is located on the completed axis. -/
def Missing (x r : List Int) : Prop := ∃ t, r.Perm (t :: x)

private theorem one_away {x r : List Int} (nx : x.Nodup)
    (lx : x.length = 9) (lr : r.length = 10) (s : x ⊆ r) : Missing x r := by
  obtain ⟨u,hu⟩ := Even.extraction _ _ nx s
  have hlen := hu.length_eq
  rw [List.length_append] at hlen
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 by omega)
  exact ⟨t, hu.trans List.perm_append_comm⟩

private theorem zero_subset {x y l : List Int} (cov : Cover x y l l) (z : 0 ∈ x) : y ⊆ l := by
  intro a ha
  simpa using cov 0 z a ha

theorem fill_rectangle {r y l : List Int} (nr : r.Nodup) (ny : y.Nodup)
    (lr : r.length = 10) (ly : y.length = 9) (ll : l.length = 9)
    (sr : Symmetric r) (sl : Symmetric l) (cov : Cover r y l l) :
    Missing y r ∧ Cover r r l l ∧ 0 ∉ y := by
  have nz : 0 ∉ y := by
    intro z
    have := Even.size nr (zero_subset (flip cov sl) z)
    omega
  have hc := flip (mirror_cover (flip cov sl)) sl
  have b := widen ny ly nz
  have h := Spacing.two_directions nr (mirror_nd _) (by omega) (by omega) hc
  have e := (centred_square nr (mirror_nd _) hc (by omega) (by omega)
    sr (mirror_symm _) sl).1
  exact ⟨one_away ny ly lr (fun _ hz => e.symm.subset (incl _ hz)),
    fun a ha b hb => hc a ha b (e.subset hb), nz⟩

theorem fill_minor {x y l : List Int} (nx : x.Nodup) (ny : y.Nodup)
    (lx : x.length = 9) (ly : y.length = 9) (ll : l.length = 9)
    (sl : Symmetric l) (zl : 0 ∈ l) (cov : Cover x y l l) :
    (x.Perm l ∧ y.Perm l ∧ Cover l l l l) ∨
    (0 ∉ x ∧ 0 ∉ y ∧ ∃ v : List Int, v.Nodup ∧ Symmetric v ∧ v.length = 10 ∧
      Missing x v ∧ Missing y v ∧ Cover v v l l) := by
  by_cases cent : 0 ∈ x ∨ 0 ∈ y
  · left
    have zx : 0 ∈ x := by
      rcases cent with z|z
      · exact z
      · exact (perm_of_subset nx (zero_subset (flip cov sl) z) (by omega)).symm.subset zl
    have py := perm_of_subset ny (zero_subset cov zx) (by omega)
    have px := perm_of_subset nx (zero_subset (flip cov sl) (py.symm.subset zl)) (by omega)
    exact ⟨px, py, fun a ha b hb => cov a (px.symm.subset ha) b (py.symm.subset hb)⟩
  have zx : 0 ∉ x := fun h => cent (.inl h)
  have zy : 0 ∉ y := fun h => cent (.inr h)
  have bx := widen nx lx zx
  have by' := widen ny ly zy
  have hc := flip (mirror_cover (flip (mirror_cover cov) sl)) sl
  have b := Spacing.two_directions (mirror_nd _) (mirror_nd _) (by omega) (by omega) hc
  have e := (centred_square (mirror_nd _) (mirror_nd _) hc (by omega) (by omega)
    (mirror_symm _) (mirror_symm _) sl).1
  exact .inr ⟨zx, zy, mirror x, mirror_nd _, mirror_symm _, by omega,
    one_away nx lx (by omega) (incl x), one_away ny ly (by omega)
    (fun _ hz => e.symm.subset (incl _ hz)), fun a ha b hb => hc a ha b (e.subset hb)⟩

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

structure TenCompletion (r u x y l : List Int) : Prop where
  xMiss : Missing x u
  yMiss : Missing y r
  xFree : 0 ∉ x
  yFree : 0 ∉ y
  left : Cover r r l l
  right : Cover u u l l

theorem Ten.complete (h : Ten qs i j a b p q) :
    TenCompletion (sub (R qs i a) p) (sub (U qs j b) q) (sub (X qs i a) p)
      (sub (Y qs j b) q) (sub (F qs a b) (q-p)) := by
  have t := h.data
  obtain ⟨y, r, zy⟩ := fill_rectangle (sub_nd t.xNodup p)
    (sub_nd (U_nd qs j (b+2)) q) (by simp [sub,t.xSize])
    (by change (sub (Y qs j b) q).length = 9; simp [sub,h.ySize])
    (by simp [sub,t.dSize]) t.xSymm t.symmetric (shifted_cover t h.first)
  obtain ⟨x, u, zx⟩ := fill_rectangle (sub_nd t.yNodup q)
    (sub_nd (R_nd qs i (a+2)) p) (by simp [sub,t.ySize])
    (by change (sub (X qs i a) p).length = 9; simp [sub,h.xSize])
    (by simp [sub,t.dSize]) t.ySymm t.symmetric (flip (shifted_cover t h.second) t.symmetric)
  exact ⟨x, y, zx, zy, r, u⟩

structure NineCompletion (w x y l : List Int) : Prop where
  major : Cover w w l l
  minor : (x.Perm l ∧ y.Perm l ∧ Cover l l l l) ∨
    (0 ∉ x ∧ 0 ∉ y ∧ ∃ v : List Int, v.Nodup ∧ Symmetric v ∧ v.length = 10 ∧
      Missing x v ∧ Missing y v ∧ Cover v v l l)

theorem Nine.complete (h : Nine qs i j a b p q) :
    NineCompletion (sub (R qs i a) p) (sub (X qs i a) p)
      (sub (Y qs j b) q) (sub (D qs a b) (q-p)) := by
  have t := h.data
  refine ⟨fun x hx y hy => shifted_cover t h.square x hx y (h.agree.subset hy), ?_⟩
  exact fill_minor (sub_nd (R_nd qs i (a+2)) p) (sub_nd (U_nd qs j (b+2)) q)
    (by change (sub (X qs i a) p).length = 9; simp [sub,h.xSize])
    (by change (sub (Y qs j b) q).length = 9; simp [sub,h.ySize])
    (by simp [sub,t.dSize]) t.symmetric t.centre (shifted_cover t h.minor)

end Queen75.Large
