import Std

/-!
Arithmetic reductions used in Part II. Coordinates here have been translated
to an integral centre, so both the coordinates and the labels are signed.
These lemmas start with the explicit hypotheses of the relevant reductions.
-/
namespace Queen75

private theorem subsetCard {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp nd
    have hy : x ∈ ys := sub List.mem_cons_self
    have hs : xs ⊆ ys.erase x := by
      intro y h
      have ne : y ≠ x := by rintro rfl; exact hx h
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ h))
    have h := ih hd hs
    rw [List.length_erase_of_mem hy] at h
    have pos : 0 < ys.length := List.length_pos_iff.mpr (by rintro rfl; simp at hy)
    simp only [List.length_cons]
    omega

/-- One parity of the vacant lines on a translated 75-by-75 board. -/
structure ParityAxis (xs : List Int) : Prop where
  distinct : xs.Nodup
  many : 17 ≤ xs.length
  bounds : ∃ c : Int, ∀ x ∈ xs, c ≤ x ∧ x ≤ c + 74
  parity : ∀ x ∈ xs, ∀ y ∈ xs, x % 2 = y % 2

private theorem nonmultiple {xs : List Int} (h : ParityAxis xs) :
    ∃ x ∈ xs, x % 3 ≠ 0 := by
  obtain ⟨c,hc⟩ := h.bounds
  by_cases good : ∃ x ∈ xs, x % 3 ≠ 0
  · exact good
  have m : ∀ x ∈ xs, x % 3 = 0 := by
    intro x hx
    by_cases ht : x % 3 = 0
    · exact ht
    exact False.elim (good ⟨x,hx,ht⟩)
  let bin : Int → Nat := fun x => ((x - c) / 6).toNat
  have nd : (xs.map bin).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ h.distinct
    intro x y hx hy ne
    have ex := hc x hx
    have ey := hc y hy
    have px := m x hx
    have py := m y hy
    have p := h.parity x hx y hy
    unfold bin
    omega
  have sub : xs.map bin ⊆ List.range 13 := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    have ex := hc x hx
    apply List.mem_range.mpr
    unfold bin
    omega
  have cap := subsetCard nd sub
  rw [List.length_map,List.length_range] at cap
  have := h.many
  omega

/-- All labels other than those in the two exception lists are multiples
of three. This necessary condition relaxes coverage by those ordinary labels. -/
def ModThreeCover (xs ys ds ss : List Int) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys,
    (y - x) % 3 = 0 ∨ (y + x) % 3 = 0 ∨ y - x ∈ ds ∨ y + x ∈ ss

private def atColumn (x : Int) (ds ss : List Int) :=
  (ds.map fun d => d + x) ++ (ss.map fun s => s - x)

private theorem exceptions {xs ys ds ss : List Int} (cov : ModThreeCover xs ys ds ss)
    {x y : Int} (hx : x ∈ xs) (hy : y ∈ ys)
    (unlike : (x % 3 = 0 ∧ y % 3 ≠ 0) ∨ (x % 3 ≠ 0 ∧ y % 3 = 0)) :
    y ∈ atColumn x ds ss := by
  unfold atColumn
  rcases cov x hx y hy with h|h|h|h
  · omega
  · omega
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y-x,h,by omega⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y+x,h,by omega⟩))

private theorem noMultCols {xs ys ds ss : List Int}
    (ax : ParityAxis xs) (ay : ParityAxis ys)
    (cov : ModThreeCover xs ys ds ss) (few : ds.length + ss.length ≤ 4) :
    ∀ x ∈ xs, x % 3 ≠ 0 := by
  obtain ⟨z,hz,nz⟩ := nonmultiple ax
  intro x hx mx
  have hs : ys ⊆ (atColumn x ds ss ++ atColumn z ds ss) := by
    intro y hy
    apply List.mem_append.mpr
    by_cases my : y % 3 = 0
    · exact .inr (exceptions cov hz hy (.inr ⟨nz,my⟩))
    · exact .inl (exceptions cov hx hy (.inl ⟨mx,my⟩))
  have cap := subsetCard ay.distinct hs
  simp only [atColumn,List.length_append,List.length_map] at cap
  have := ay.many
  omega

/-- Part II.10.2, also for the size-17 axes in II.13 and II.14.
A multiple and a nonmultiple on one axis would force all opposite
coordinates into two lists of at most four exceptions apiece. -/
theorem no_vacant_multiples_of_three {xs ys ds ss : List Int}
    (ax : ParityAxis xs) (ay : ParityAxis ys)
    (cov : ModThreeCover xs ys ds ss) (few : ds.length + ss.length ≤ 4) :
    (∀ x ∈ xs, x % 3 ≠ 0) ∧ (∀ y ∈ ys, y % 3 ≠ 0) := by
  refine ⟨noMultCols ax ay cov few, ?_⟩
  have tr : ModThreeCover ys xs (ds.map fun d => -d) ss := by
    intro y hy x hx
    rcases cov x hx y hy with h|h|h|h
    · left; omega
    · right; left; omega
    · right; right; left
      exact List.mem_map.mpr ⟨y-x,h,by omega⟩
    · right; right; right
      rw [Int.add_comm]
      exact h
  exact noMultCols ay ax tr (by rw [List.length_map]; exact few)

end Queen75

namespace Queen75

/-- Part II.10.5. The extrema are explicit so there is no convention
about minima or maxima of empty lists. The radius lists omit duplicates. -/
structure RadiusAxis (xs : List Int) (k a b : Int) : Prop where
  distinct : xs.Nodup
  many : 9 ≤ xs.length
  left : a ∈ xs
  right : b ∈ xs
  pos : 0 < a
  bounds : ∀ x ∈ xs, a ≤ x ∧ x ≤ b
  parity : ∀ x ∈ xs, x % 2 = k % 2

/-- The necessary condition for the common diagonal lists with ordinary
labels from -16 to 16 and two exceptional labels of absolute value 2k. -/
def RadiusCover (xs ys : List Int) (k : Int) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, (x ≤ y + 16 ∧ y ≤ x + 16) ∨
    x + y = 2 * k ∨ x - y = 2 * k ∨ y - x = 2 * k

private theorem flipCover {xs ys : List Int} {k : Int}
    (h : RadiusCover xs ys k) : RadiusCover ys xs k := by
  intro y hy x hx
  have := h x hx y hy
  omega

/-- Integers in the closed interval, starting at a with step two. -/
def radii (a b : Int) : List Int :=
  (List.range ((b-a)/2+1).toNat).map (fun (i : Nat) => a + 2 * (i : Int))

private theorem radiiMem {a b x : Int} (p : x % 2 = a % 2) (l : a ≤ x) (u : x ≤ b) :
    x ∈ radii a b := by
  apply List.mem_map.mpr
  refine ⟨((x-a)/2).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega

private theorem cap {xs : List Int} {k a b lo hi : Int}
    (ax : RadiusAxis xs k a b) (par : lo % 2 = k % 2) (others : List Int)
    (h : ∀ x ∈ xs, (lo ≤ x ∧ x ≤ hi) ∨ x ∈ others) :
    9 ≤ ((hi-lo)/2+1).toNat + others.length := by
  have sub : xs ⊆ radii lo hi ++ others := by
    intro x hx
    apply List.mem_append.mpr
    rcases h x hx with ⟨l,u⟩|alt
    · exact .inl (radiiMem ((ax.parity x hx).trans par.symm) l u)
    · exact .inr alt
  have lim := subsetCard ax.distinct sub
  rw [List.length_append,radii,List.length_map,List.length_range] at lim
  exact Nat.le_trans ax.many lim

private def rexc (y k : Int) := [y + 2*k, max (y - 2*k) (2*k - y)]

private theorem radiusStep {xs ys : List Int} {k a b x y : Int}
    (ax : RadiusAxis xs k a b) (cov : RadiusCover xs ys k) (hx : x ∈ xs) (hy : y ∈ ys) :
    (x ≤ y + 16 ∧ y ≤ x + 16) ∨ x ∈ rexc y k := by
  have hb := ax.bounds x hx
  have hp := ax.pos
  have := cov x hx y hy
  simp only [rexc,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem roughWidth {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k) :
    d ≤ c + 24 := by
  have pd := ay.parity d ay.right
  have bound := cap (lo:=d-16) (hi:=c+16) ax (by omega) (rexc c k ++ rexc d k) (by
    intro x hx
    rw [List.mem_append]
    rcases radiusStep ax cov hx ay.left with h1|h1
    · rcases radiusStep ax cov hx ay.right with h2|h2
      · left; omega
      · exact .inr (.inr h2)
    · exact .inr (.inl h1))
  have : (rexc c k ++ rexc d k).length = 4 := rfl
  omega

private theorem noBigGap {xs ys : List Int} {k a b c d x y : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) (hx : x ∈ xs) (hy : y ∈ ys) : y - x ≠ 2*k := by
  intro eq
  have w := roughWidth ay ax (flipCover cov)
  have py := ay.parity y hy
  have bx := ax.bounds x hx
  have bound := cap (lo:=y-16) (hi:=y-12) ax (by omega) (rexc y k) (by
    intro v hv
    rcases radiusStep ax cov hv hy with h|h
    · have := ax.bounds v hv
      left; omega
    · exact .inr h)
  have : (rexc y k).length = 2 := rfl
  omega

private theorem narrow {xs ys : List Int} {k a b c d x y : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) (hx : x ∈ xs) (hy : y ∈ ys) :
    (x ≤ y+16 ∧ y ≤ x+16) ∨ (x+y = 2*k ∧ (x ≥ y+20 ∨ y ≥ x+20)) := by
  have e := noBigGap ax ay cov hk hx hy
  have f := noBigGap ay ax (flipCover cov) hk hy hx
  have z := cov x hx y hy
  have i := ax.parity x hx
  have j := ay.parity y hy
  omega

private theorem widthBounds {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) : a+16 ≤ b ∧ b ≤ a+20 := by
  have pa := ax.parity a ax.left
  have pb := ax.parity b ax.right
  have lo := cap (lo:=a) (hi:=b) ax pa [] (fun x hx => .inl (ax.bounds x hx))
  have hi := cap (lo:=b-16) (hi:=a+16) ay (by omega) [2*k-a,2*k-b] (by
    intro y hy
    have z := narrow ax ay cov hk ax.left hy
    have w := narrow ax ay cov hk ax.right hy
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega)
  simp only [List.length_cons,List.length_nil] at lo hi
  omega

end Queen75

namespace Queen75

private theorem wideEnd {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) (hc : c+20 ≤ b) :
    (a = k-8 ∧ b = k+10 ∧ c = k-10 ∧ d = k+8) ∨
    (a = k-10 ∧ b = k+10 ∧ c = k-10 ∧ d = k+10) := by
  have wx := widthBounds ax ay cov hk
  have wy := widthBounds ay ax (flipCover cov) hk
  have u := narrow ax ay cov hk ax.right ay.left
  have v := narrow ax ay cov hk ax.left ay.right
  have e : b+c = 2*k := by omega
  have pa := ax.parity a ax.left
  have pb := ax.parity b ax.right
  have l := cap (lo:=a) (hi:=c+16) ax pa [b] (by
    intro x hx
    have r := ax.bounds x hx
    have m := narrow ax ay cov hk hx ay.left
    rw [List.mem_singleton]
    omega)
  have r := cap (lo:=b-16) (hi:=d) ay (by omega) [c] (by
    intro y hy
    have s := ay.bounds y hy
    have m := narrow ax ay cov hk ax.right hy
    rw [List.mem_singleton]
    omega)
  simp only [List.length_cons,List.length_nil] at l r
  omega

/-- Same support, allowing arbitrary enumeration of each axis. -/
def SameRadii (xs ys : List Int) : Prop := ∀ x, x ∈ xs ↔ x ∈ ys

private theorem fullNine {xs targets : List Int} {k a b : Int}
    (ax : RadiusAxis xs k a b) (n : targets.length = 9) (sub : xs ⊆ targets) :
    SameRadii xs targets := by
  intro x
  refine ⟨fun h => sub h, ?_⟩
  intro hx
  by_cases h : x ∈ xs
  · exact h
  have nd : (x :: xs).Nodup := List.nodup_cons.mpr ⟨h,ax.distinct⟩
  have hsub : x :: xs ⊆ targets := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · exact hx
    · exact sub ht
  have s := subsetCard nd hsub
  rw [List.length_cons] at s
  have := ax.many
  omega

def highRadii (k : Int) := radii (k-8) (k+6) ++ [k+10]
def lowRadii (k : Int) := [k-10] ++ radii (k-6) (k+8)
def doubleRadii (k : Int) := [k-10,k+10] ++ radii (k-6) (k+6)

private theorem consecutive {xs : List Int} {k a b : Int}
    (ax : RadiusAxis xs k a b) (h : b = a+16) : SameRadii xs (radii a (a+16)) := by
  refine fullNine ax ?_ ?_
  · rw [radii,List.length_map,List.length_range]
    omega
  · intro x hx
    have p := ax.parity a ax.left
    have q := ax.parity x hx
    have u := ax.bounds x hx
    exact radiiMem (by omega) u.1 (by omega)

private theorem bothWide {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) (e₁ : a = k-10) (e₂ : b = k+10)
    (e₃ : c = k-10) (e₄ : d = k+10) : SameRadii xs (doubleRadii k) := by
  refine fullNine ax ?_ ?_
  · rw [doubleRadii,List.length_append,radii,List.length_map,List.length_range]
    simp only [List.length_cons,List.length_nil]
    omega
  · intro x hx
    have p := ax.parity x hx
    have r := ax.bounds x hx
    have m := narrow ax ay cov hk hx ay.left
    have n := narrow ax ay cov hk hx ay.right
    rw [doubleRadii,List.mem_append,List.mem_cons,List.mem_singleton]
    by_cases h : x = k-10 ∨ x = k+10
    · exact .inl h
    · exact .inr (radiiMem (by omega) (by omega) (by omega))

private theorem widePattern {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) (hc : c+20 ≤ b) :
    (SameRadii xs (highRadii k) ∧ SameRadii ys (lowRadii k)) ∨
    (SameRadii xs (doubleRadii k) ∧ SameRadii ys (doubleRadii k)) := by
  rcases wideEnd ax ay cov hk hc with ⟨e₁,e₂,e₃,e₄⟩|⟨e₁,e₂,e₃,e₄⟩
  · left
    constructor
    · refine fullNine ax ?_ ?_
      · rw [highRadii,List.length_append,radii,List.length_map,List.length_range]
        simp only [List.length_cons,List.length_nil]
        omega
      · intro x hx
        have p := ax.parity x hx
        have r := ax.bounds x hx
        have m := narrow ax ay cov hk hx ay.left
        rw [highRadii,List.mem_append,List.mem_singleton]
        by_cases h : x = k+10
        · exact .inr h
        exact .inl (radiiMem (by omega) (by omega) (by omega))
    · refine fullNine ay ?_ ?_
      · rw [lowRadii,List.length_append,radii,List.length_map,List.length_range]
        simp only [List.length_cons,List.length_nil]
        omega
      · intro y hy
        have p := ay.parity y hy
        have r := ay.bounds y hy
        have m := narrow ax ay cov hk ax.right hy
        rw [lowRadii,List.mem_append,List.mem_singleton]
        by_cases h : y = k-10
        · exact .inl h
        exact .inr (radiiMem (by omega) (by omega) (by omega))
  · exact .inr ⟨bothWide ax ay cov hk e₁ e₂ e₃ e₄,
                bothWide ay ax (flipCover cov) hk e₃ e₄ e₁ e₂⟩

/-- The complete radius-set alternative in Part II.10.5. The width-16
case uses consecutive radii. The width-18 case has one high and one
low axis. At width 20 both supports have two internal omissions. -/
theorem radius_classification {xs ys : List Int} {k a b c d : Int}
    (ax : RadiusAxis xs k a b) (ay : RadiusAxis ys k c d) (cov : RadiusCover xs ys k)
    (hk : 18 ≤ k) :
    (SameRadii xs (radii a (a+16)) ∧ SameRadii ys (radii a (a+16))) ∨
    (SameRadii xs (highRadii k) ∧ SameRadii ys (lowRadii k)) ∨
    (SameRadii xs (lowRadii k) ∧ SameRadii ys (highRadii k)) ∨
    (SameRadii xs (doubleRadii k) ∧ SameRadii ys (doubleRadii k)) := by
  by_cases h : c+20 ≤ b
  · rcases widePattern ax ay cov hk h with h|h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  by_cases g : a+20 ≤ d
  · rcases widePattern ay ax (flipCover cov) hk g with h|h
    · exact .inr (.inr (.inl h.symm))
    · exact .inr (.inr (.inr h.symm))
  have wx := widthBounds ax ay cov hk
  have wy := widthBounds ay ax (flipCover cov) hk
  have u := narrow ax ay cov hk ax.right ay.left
  have v := narrow ax ay cov hk ax.left ay.right
  have ac : a = c := by omega
  subst c
  exact .inl ⟨consecutive ax (by omega),consecutive ay (by omega)⟩

end Queen75
