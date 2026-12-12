import Queen75.FourthBand

/-!
# The endpoint alternatives for the two extra diagonal labels

Write B = A-18 and L = A+B. Only eight pairs of endpoints
can create the outer labels ±18, ±L. Using the two missing
axis coordinates as parameters gives a closed disjunction.
In the common branch one may negate one list to match the other.
The other branches require aligned or oppositely aligned omissions.
-/
namespace Queen75.Large
open Queen75.Four Queen75.ZI

namespace Outer

private abbrev One (a b c d : Prop) : Prop :=
  ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (a ∧ d) ∧ ¬ (b ∧ c) ∧ ¬ (b ∧ d) ∧ ¬ (c ∧ d)

private abbrev Two (a b c d : Prop) : Prop :=
  ¬ (a ∧ b ∧ c) ∧ ¬ (a ∧ b ∧ d) ∧ ¬ (a ∧ c ∧ d) ∧ ¬ (b ∧ c ∧ d)

abbrev Choices (a b c d e f g h : Prop) : Prop :=
  (a ∧ b ∧ e ∧ f) ∨ (c ∧ d ∧ g ∧ h) ∨
  ((a ∧ c ∨ b ∧ d) ∧ (e ∧ g ∨ f ∧ h)) ∨
  ((a ∧ d ∨ b ∧ c) ∧ (e ∧ h ∨ f ∧ g))

abbrev Cases (a b c d u v : Prop) : Prop :=
  (u ∧ v) ∨ (a ∧ b ∧ u) ∨ (c ∧ d ∧ v)

set_option synthInstance.maxSize 32768 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem chart_bool :
    ∀ x x' u u' : Bool, One x x' u u' →
    ∀ y y' v v' : Bool, One y y' v v' →
    ∀ a b c d : Bool, Two a b c d →
    ∀ e f g h : Bool, Two e f g h →
    (x ∨ v ∨ b ∨ g) → (x ∨ v' ∨ d ∨ e) →
    (x' ∨ v ∨ c ∨ f) → (x' ∨ v' ∨ a ∨ h) →
    (u ∨ y ∨ a ∨ g) → (u ∨ y' ∨ d ∨ f) →
    (u' ∨ y ∨ c ∨ e) → (u' ∨ y' ∨ b ∨ h) →
    Choices a b c d e f g h ∨
    (x ∧ y ∧ Cases a b c d f h) ∨ (x' ∧ y' ∧ Cases a b c d e g) ∨
    (u ∧ v ∧ Cases a b c d e h) ∨ (u' ∧ v' ∧ Cases a b c d f g) ∨
    (x' ∧ y ∧ Cases e f g h b d) ∨ (x ∧ y' ∧ Cases e f g h a c) ∨
    (u' ∧ v ∧ Cases e f g h a d) ∨ (u ∧ v' ∧ Cases e f g h b c) := by
  unfold One Two Choices Cases
  decide +kernel

private theorem chart {x x' u u' y y' v v' a b c d e f g h : Prop}
    (cx : One x x' u u') (cy : One y y' v v')
    (cd : Two a b c d) (cs : Two e f g h)
    (e1 : x ∨ v ∨ b ∨ g) (e2 : x ∨ v' ∨ d ∨ e)
    (e3 : x' ∨ v ∨ c ∨ f) (e4 : x' ∨ v' ∨ a ∨ h)
    (e5 : u ∨ y ∨ a ∨ g) (e6 : u ∨ y' ∨ d ∨ f)
    (e7 : u' ∨ y ∨ c ∨ e) (e8 : u' ∨ y' ∨ b ∨ h) :
    Choices a b c d e f g h ∨
    (x ∧ y ∧ Cases a b c d f h) ∨ (x' ∧ y' ∧ Cases a b c d e g) ∨
    (u ∧ v ∧ Cases a b c d e h) ∨ (u' ∧ v' ∧ Cases a b c d f g) ∨
    (x' ∧ y ∧ Cases e f g h b d) ∨ (x ∧ y' ∧ Cases e f g h a c) ∨
    (u' ∧ v ∧ Cases e f g h a d) ∨ (u ∧ v' ∧ Cases e f g h b c) := by
  classical
  have hh := chart_bool (decide x) (decide x') (decide u) (decide u')
    (by simpa only [decide_eq_true_eq] using cx)
    (decide y) (decide y') (decide v) (decide v')
    (by simpa only [decide_eq_true_eq] using cy)
    (decide a) (decide b) (decide c) (decide d)
    (by simpa only [decide_eq_true_eq] using cd)
    (decide e) (decide f) (decide g) (decide h)
    (by simpa only [decide_eq_true_eq] using cs)
  simp only [decide_eq_true_eq] at hh
  exact hh e1 e2 e3 e4 e5 e6 e7 e8

def Common (L : Int) (d s : List Int) : Prop :=
  Choices (18 ∈ d) (-18 ∈ d) (L ∈ d) (-L ∈ d) (18 ∈ s) (-18 ∈ s) (L ∈ s) (-L ∈ s)

def ABC (L u v : Int) (d s : List Int) : Prop :=
  Cases (18 ∈ d) (-18 ∈ d) (L ∈ d) (-L ∈ d) (u ∈ s) (v ∈ s)

def Family (A m n : Int) (d s : List Int) : Prop :=
  let B := A-18
  let L := 2*A-18
  Common L d s ∨
    (m=A ∧ n=A ∧ ABC L (-18) (-L) d s) ∨ (m= -A ∧ n= -A ∧ ABC L 18 L d s) ∨
    (m=B ∧ n=B ∧ ABC L 18 (-L) d s) ∨ (m= -B ∧ n= -B ∧ ABC L (-18) L d s) ∨
    (m= -A ∧ n=A ∧ ABC L (-18) (-L) s d) ∨ (m=A ∧ n= -A ∧ ABC L 18 L s d) ∨
    (m= -B ∧ n=B ∧ ABC L 18 (-L) s d) ∨ (m=B ∧ n= -B ∧ ABC L (-18) L s d)

private theorem one {A : Int} (m : Int) (h : 24 ≤ A) :
    One (m=A) (m= -A) (m=A-18) (m= -(A-18)) := by
  unfold One
  omega

private theorem two {L : Int} (x y : Int) (h : 18 < L) :
    Two (18 ∈ [x,y]) (-18 ∈ [x,y]) (L ∈ [x,y]) (-L ∈ [x,y]) := by
  simp only [Two,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem endpoints {A : Nat} (h : A ∈ bandEnds) :
    24 ≤ (A:Int) ∧ (A:Int) ∈ Z A ∧ -(A:Int) ∈ Z A ∧
    (A:Int)-18 ∈ Z A ∧ -((A:Int)-18) ∈ Z A := by
  have check : ∀ a ∈ bandEnds, 24 ≤ (a:Int) ∧ (a:Int) ∈ Z a ∧ -(a:Int) ∈ Z a ∧
      (a:Int)-18 ∈ Z a ∧ -((a:Int)-18) ∈ Z a := by decide +kernel
  exact check A h

theorem classify {A : Nat} {d₁ d₂ s₁ s₂ m n : Int} {xs ys ds ss : List Int}
    (h : A ∈ bandEnds) (mx : (Z A).Perm (m :: xs)) (my : (Z A).Perm (n :: ys))
    (pd : ds.Perm (kernelLabels ++ [d₁,d₂])) (ps : ss.Perm (kernelLabels ++ [s₁,s₂]))
    (cov : Cover xs ys ds ss) : Family A m n [d₁,d₂] [s₁,s₂] := by
  obtain ⟨lo,pa,na,pb,nb⟩ := endpoints h
  have big : 18 < 2*(A:Int)-18 := by omega
  have clear {u : Int} (hu : u ≤ -18 ∨ 18 ≤ u) : u ∉ kernelLabels := by
    have lim : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
    intro e
    have := lim _ e
    omega
  have hit {x y : Int} (hx : x ∈ Z A) (hy : y ∈ Z A) {u v : Int}
      (ex : y-x = u) (ey : y+x = v)
      (du : u ≤ -18 ∨ 18 ≤ u) (sv : v ≤ -18 ∨ 18 ≤ v) :
      m=x ∨ n=y ∨ u ∈ [d₁,d₂] ∨ v ∈ [s₁,s₂] := by
    rcases List.mem_cons.mp (mx.subset hx) with e|zx
    · exact .inl e.symm
    rcases List.mem_cons.mp (my.subset hy) with e|zy
    · exact .inr (.inl e.symm)
    have c := cov x zx y zy
    rw [ex,ey] at c
    exact .inr (.inr (c.imp
      (fun d => (List.mem_append.mp (pd.subset d)).resolve_left (clear du))
      (fun s => (List.mem_append.mp (ps.subset s)).resolve_left (clear sv))))
  apply chart (one m lo) (one n lo) (two d₁ d₂ big) (two s₁ s₂ big)
  · exact hit pa pb (by omega) (by omega) (by omega) (by omega)
  · exact hit pa nb (by omega) (by omega) (by omega) (by omega)
  · exact hit na pb (by omega) (by omega) (by omega) (by omega)
  · exact hit na nb (by omega) (by omega) (by omega) (by omega)
  · exact hit pb pa (by omega) (by omega) (by omega) (by omega)
  · exact hit pb na (by omega) (by omega) (by omega) (by omega)
  · exact hit nb pa (by omega) (by omega) (by omega) (by omega)
  · exact hit nb na (by omega) (by omega) (by omega) (by omega)

end Outer

/-- Both selected and complementary vacancy products use the same
unrestricted pair of label lists. -/
theorem all_cover {qs : List Cell} {i j : Nat} (p q : Int)
    (c : GridCovered (cols qs i) (rows qs j) (Spacing.colour qs 1)) :
    Cover (sub (axis (cols qs i)) p) (sub (axis (rows qs j)) q)
      (diffAll qs p q) (sumAll qs p q) := by
  apply translate_cover
  apply axis_cover
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := c x hx y hy
  rcases h with h|h
  · exact .inl (List.mem_map.mpr ⟨z,hz,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨z,hz,by omega⟩)

def Chart (qs : List Cell) (i j : Nat) (p q : Int) : Prop :=
  ∃ A ∈ bandEnds, ∃ m n d₁ d₂ s₁ s₂ : Int,
    (Z A).Perm (m :: sub (axis (cols qs i)) p) ∧
    (Z A).Perm (n :: sub (axis (rows qs j)) q) ∧
    (diffAll qs p q).Perm (kernelLabels ++ [d₁,d₂]) ∧
    (sumAll qs p q).Perm (kernelLabels ++ [s₁,s₂]) ∧
    Outer.Family A m n [d₁,d₂] [s₁,s₂]

theorem Band.chart {qs : List Cell} {i j : Nat} {p q : Int}
    (sel : SelectedGrid qs i j) (b : Band qs i j p q) : Chart qs i j p q := by
  obtain ⟨A,hA,⟨⟨m,mx⟩,⟨n,my⟩⟩,d₁,d₂,s₁,s₂,pd,ps⟩ := b
  exact ⟨A,hA,m,n,d₁,d₂,s₁,s₂,mx,my,pd,ps,
    Outer.classify hA mx my pd ps (all_cover p q sel.covered)⟩

end Queen75.Large
