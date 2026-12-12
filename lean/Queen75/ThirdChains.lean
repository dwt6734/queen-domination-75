import Queen75.ThirdNormalized
import Queen75.FourthCenter

/-!
# Part III. The two progressions

At most two endpoints imply a chain of length at least five. This
bounds the step before any classification. At step 4 an internal gap
on the positive side would produce three endpoints. At step 12 the
nonzero residues modulo three account for both endpoints.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.Large Queen75.Large.Central

variable {Z W F L : List Int} {g : Int}

private theorem maximum {xs : List Int} (p : 0 < xs.length) :
    ∃ a, a ∈ xs ∧ ∀ x ∈ xs, x ≤ a := by
  letI : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨by intros; omega⟩
  cases e : xs.max? with
  | none =>
    have := List.max?_eq_none_iff.mp e
    simp [this] at p
  | some t =>
    exact ⟨t,(List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
      (by intros; omega) (fun _ _ _ => Int.max_le)).mp e⟩

private theorem no_three {l : List Int} (s : l.length≤2) {x y z : Int}
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (d : x≠y) (e : y≠z) (f : x≠z) : False := by
  have n : [x,y,z].Nodup := by simp [d,e,f]
  have sub : [x,y,z] ⊆ l := by simp [a,b,c]
  have := size_subset n sub
  simp at this
  omega

theorem Normalized.five_chain (c : Normalized Z W F L g) :
    ∃ x ∈ W, x+4*g ∈ W ∧ x+8*g ∈ W ∧ x+12*g ∈ W ∧ x+16*g ∈ W := by
  let E := ends W (4*g)
  by_cases h : ∃ x ∈ W, x+4*g ∈ W ∧ x+8*g ∈ W ∧ x+12*g ∈ W ∧ x+16*g ∈ W
  · exact h
  have sub : W ⊆ E ++ E.map (·-4*g) ++ E.map (·-8*g) ++ E.map (·-12*g) := by
    intro x hx
    simp only [List.mem_append,List.mem_map]
    by_cases m : x+4*g ∈ W
    · by_cases n : x+8*g ∈ W
      · by_cases p : x+12*g ∈ W
        · exact .inr ⟨x+12*g,mem_ends.mpr ⟨p,fun hm => h ⟨x,hx,m,n,p,by
            rw [show x+16*g=x+12*g+4*g by omega]; exact hm⟩⟩,by omega⟩
        · exact .inl (.inr ⟨x+8*g,mem_ends.mpr ⟨n,by
            rw [show x+8*g+4*g=x+12*g by omega]; exact p⟩,by omega⟩)
      · exact .inl (.inl (.inr ⟨x+4*g,mem_ends.mpr ⟨m,by
          rw [show x+4*g+4*g=x+8*g by omega]; exact n⟩,by omega⟩))
    · exact .inl (.inl (.inl (mem_ends.mpr ⟨hx,m⟩)))
  have b := size_subset c.nd sub
  simp only [c.len,List.length_append,List.length_map,E] at b
  have := c.few
  omega

theorem Normalized.steps (c : Normalized Z W F L g) : g=1 ∨ g=3 := by
  obtain ⟨x,hx,_,_,_,m⟩ := c.five_chain
  have := c.bound _ hx
  have := c.bound _ m
  have := c.pos
  have := c.odd
  omega

private theorem next (c : Normalized Z W F L 1) {x y : Int}
    (hx : x ∈ W) (hy : y ∈ W) (p : 0<x) (h : x<y)
    (e : ∀ t ∈ W, x<t → t<y → False) : y=x+4 := by
  have := c.residue _ hx _ hy
  by_cases q : y=x+4
  · exact q
  have m : x ∈ ends W (4*1) := mem_ends.mpr ⟨hx,fun hh => e _ hh (by omega) (by omega)⟩
  have n : -y ∈ ends W (4*1) :=
    mem_ends.mpr ⟨c.sw _ hy,fun hh => e _ (c.sw _ hh) (by omega) (by omega)⟩
  obtain ⟨b,hb,s⟩ := maximum (xs:=W) (by rw [c.len]; decide)
  have z : b ∈ ends W (4*1) := mem_ends.mpr ⟨hb,fun hh => by have := s _ hh; omega⟩
  have := s _ hy
  exact (no_three c.few m n z (by omega) (by omega) (by omega)).elim

def chain (b g : Int) := [b,b-4*g,b-8*g,b-12*g,b-16*g]
def signedChain (b g : Int) := chain b g ++ (chain b g).map Neg.neg

private theorem step_one (c : Normalized Z W F L 1) :
    ∃ b : Int, 17≤b ∧ b≤36 ∧ b%2=0 ∧ W.Perm (signedChain b 1) := by
  have nz := symmetric_no_zero c.nd c.sw (by rw [c.len])
  have count := count_pos c.nd c.sw nz
  rw [c.len] at count
  obtain ⟨a,b,d,e,f,h⟩ := five (xs:=pos W) (by omega)
  have ord := sorted_pos c.nd
  rw [h] at ord
  simp at ord
  have m (x : Int) : x ∈ W ∧ 0<x ↔ x=a ∨ x=b ∨ x=d ∨ x=e ∨ x=f := by
    rw [← mem_pos,h]; simp
  obtain ⟨ma,pa⟩ := (m a).mpr (by simp)
  obtain ⟨mb,pb⟩ := (m b).mpr (by simp)
  obtain ⟨md,pd⟩ := (m d).mpr (by simp)
  obtain ⟨me,pe⟩ := (m e).mpr (by simp)
  obtain ⟨mf,pf⟩ := (m f).mpr (by simp)
  have t (x y : Int) (mx : x ∈ W) (my : y ∈ W) (px : 0<x) (xy : x<y)
      (gap : ∀ w, (w=a ∨ w=b ∨ w=d ∨ w=e ∨ w=f) → x<w → w<y → False) : y=x+4 :=
    next c mx my px xy (fun w mw xw => gap w ((m w).mp ⟨mw,by omega⟩) xw)
  have ab := t a b ma mb pa (by omega) (by intros; omega)
  have bd := t b d mb md pb (by omega) (by intros; omega)
  have de := t d e md me pd (by omega) (by intros; omega)
  have ef := t e f me mf pe (by omega) (by intros; omega)
  have := c.bound _ mf
  have := c.residue _ mf _ (c.sw _ mf)
  refine ⟨f,by omega,by omega,by omega,perm_of_subset c.nd ?_ (by rw [c.len]; rfl)⟩
  intro x hx
  simp [signedChain,chain]
  by_cases u : 0<x
  · have := (m x).mp ⟨hx,u⟩; omega
  have px : x≠0 := by rintro rfl; exact nz hx
  have := (m (-x)).mp ⟨c.sw _ hx,by omega⟩
  omega

private theorem no_thirds (c : Normalized Z W F L 3) (x : Int) (hx : x ∈ W) :
    x%3≠0 := by
  have notall : ∃ y ∈ W, y%3≠0 := by
    apply Classical.byContradiction
    intro h
    have k : ∀ y ∈ W, y%3=0 := by
      intro y hy
      exact Classical.byContradiction (fun e => h ⟨y,hy,e⟩)
    have sub : W ⊆ [-30,-24,-18,-12,-6,0,6,12,18,24,30] := by
      intro y hy
      have := c.bound _ hy
      have := c.residue _ hy _ (c.sw _ hy)
      have := k y hy
      simp
      omega
    have pool : W ⊆ part4 [-30,-24,-18,-12,-6,0,6,12,18,24,30] x :=
      fun y hy => part4_mem.mpr ⟨sub hy,c.residue _ hy _ hx⟩
    have b := size_subset c.nd pool
    have := c.residue _ hx _ (c.sw _ hx)
    rcases (show x%4=0%4 ∨ x%4=2%4 by omega) with e|e <;>
      rw [part4_eq _ e,c.len] at b <;> exact (by decide : ¬ _ ) b
  have endpoint (y : Int) (hy : y ∈ W) :
      ∃ z ∈ ends W (4*3), z%3=y%3 := by
    let ys := W.filter (fun t => t%3==y%3)
    have l : y ∈ ys := List.mem_filter.mpr ⟨hy,by simp⟩
    obtain ⟨z,hz,m⟩ := maximum (List.length_pos_of_mem l)
    obtain ⟨u,t⟩ := List.mem_filter.mp hz
    have e := beq_iff_eq.mp t
    refine ⟨z,mem_ends.mpr ⟨u,?_⟩,e⟩
    intro v
    have := m _ (List.mem_filter.mpr ⟨v,beq_iff_eq.mpr (by omega)⟩)
    omega
  obtain ⟨y,hy,e⟩ := notall
  obtain ⟨m,a,b⟩ := endpoint x hx
  obtain ⟨n,d,f⟩ := endpoint y hy
  obtain ⟨k,h,l⟩ := endpoint (-y) (c.sw _ hy)
  intro ex
  exact no_three c.few a d h (by omega) (by omega) (by omega)


private theorem step_three (c : Normalized Z W F L 3) :
    ∃ b : Int, 24<b ∧ b≤34 ∧ b%2=0 ∧ W.Perm (signedChain b 3) := by
  obtain ⟨x,hx,a,d,e,f⟩ := c.five_chain
  obtain ⟨b,m,n,u,v,w,l⟩ : ∃ b : Int, b ∈ W ∧ b-12 ∈ W ∧ b-24 ∈ W ∧
      b-36 ∈ W ∧ b-48 ∈ W ∧ 24≤b := by
    by_cases h : 24≤x+48
    · exact ⟨x+48,f,by rw [show x+48-12=x+12*3 by omega]; exact e,
        by rw [show x+48-24=x+8*3 by omega]; exact d,
        by rw [show x+48-36=x+4*3 by omega]; exact a,
        by rw [Int.add_sub_cancel]; exact hx,h⟩
    exact ⟨-x,c.sw _ hx,
      by rw [show -x-12= -(x+4*3) by omega]; exact c.sw _ a,
      by rw [show -x-24= -(x+8*3) by omega]; exact c.sw _ d,
      by rw [show -x-36= -(x+12*3) by omega]; exact c.sw _ e,
      by rw [show -x-48= -(x+16*3) by omega]; exact c.sw _ f,by omega⟩
  have := no_thirds c b m
  have := c.bound _ m
  have := c.residue _ m _ (c.sw _ m)
  have h : 24<b := by omega
  have nd : (signedChain b 3).Nodup := by simp [signedChain,chain]; omega
  have sub : signedChain b 3 ⊆ W := by
    intro t ht
    simp only [signedChain,chain,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact m
    · exact n
    · exact u
    · exact v
    · exact w
    · exact c.sw _ m
    · exact c.sw _ n
    · exact c.sw _ u
    · exact c.sw _ v
    · exact c.sw _ w
  exact ⟨b,h,by omega,by omega,(perm_of_subset nd sub (by rw [c.len]; rfl)).symm⟩

theorem Normalized.progression (c : Normalized Z W F L g) :
    ∃ b : Int, 8*g<b ∧ b≤37-g ∧ b%2=0 ∧ W.Perm (signedChain b g) := by
  rcases c.steps with rfl|rfl
  · obtain ⟨b,p,r,e,t⟩ := step_one c
    exact ⟨b,by omega,r,e,t⟩
  exact step_three c

def outer (A g : Int) : List Int :=
  [A,A-2*g,A-4*g,A-6*g,A-8*g,A-10*g,A-12*g,A-14*g,A-16*g,A-18*g]

def fullChain (A g : Int) := outer A g ++ (outer A g).map Neg.neg

private theorem chain_membership (x b g : Int)
    (h : x-g ∈ signedChain b g ∨ x+g ∈ signedChain b g) :
    x ∈ fullChain (b+g) g := by
  simp only [fullChain,outer,signedChain,chain,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with (h|h|h|h|h|h|h|h|h|h)|(h|h|h|h|h|h|h|h|h|h)
  · left; omega
  · right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; omega
  · right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; omega

theorem Normalized.columns (c : Normalized Z W F L g) (nz : Z.Nodup) (lz : Z.length=20) :
    ∃ A : Int, 9*g<A ∧ A≤37 ∧ A%2=1 ∧ W.Perm (signedChain (A-g) g) ∧
      Z.Perm (fullChain A g) := by
  obtain ⟨b,p,r,e,t⟩ := c.progression
  have := c.odd
  refine ⟨b+g,by omega,by omega,by omega,by rwa [Int.add_sub_cancel],?_⟩
  refine perm_of_subset nz ?_ (by rw [lz]; rfl)
  intro x hx
  apply chain_membership
  rw [← t.mem_iff,← t.mem_iff]
  exact (c.cols _).mp hx

end Queen75.Third
