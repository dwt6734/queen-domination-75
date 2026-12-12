import Queen75.Eq19Shapes

/-!
# Eight possible shapes of the three completed axes

In zero-based coordinates orient the repeated column to be odd.
Both column classes and the odd row class have the same absolute
radii 2n, 2n+2, ..., 2n+18 after translation and addition of one
omitted member. The omitted column entries agree modulo four.
-/
namespace Queen75.Eq19
open Large
open Radii (signs mem_signs)

def part (n : Nat) : List Nat := [2*n,2*n+4,2*n+8,2*n+12,2*n+16]
def band (n : Nat) : List Int := template (part n) (part (n+1))

theorem band_mem {n : Nat} {z : Int} :
    z ∈ band n ↔ ∃ i : Nat, i < 10 ∧
      (z=2*(n:Int)+2*i ∨ -z=2*(n:Int)+2*i) := by
  rw [band,template,List.mem_append,mem_signs,mem_signs]
  constructor
  · rintro (⟨x,hx,e⟩|⟨x,hx,e⟩)
    · simp [part] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨4,by decide,by omega⟩
      · exact ⟨6,by decide,by omega⟩
      · exact ⟨8,by decide,by omega⟩
    · simp [part] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨3,by decide,by omega⟩
      · exact ⟨5,by decide,by omega⟩
      · exact ⟨7,by decide,by omega⟩
      · exact ⟨9,by decide,by omega⟩
  · rintro ⟨i,hi,he⟩
    by_cases e : i%2=0
    · exact .inl ⟨2*n+2*i,by simp [part]; omega,by omega⟩
    · exact .inr ⟨2*n+2*i,by simp [part]; omega,by omega⟩

private theorem table_form : ∀ t ∈ Paired.reg, ∃ n ∈ List.range 10, 2 ≤ n ∧
    ((t.1=part n ∧ t.2.1=part (n+1)) ∨ (t.1=part (n+1) ∧ t.2.1=part n)) := by
  decide +kernel

theorem perm_band {w v k : List Nat} (r : (w,v,k) ∈ Paired.reg) :
    ∃ n, 2 ≤ n ∧ n ≤ 9 ∧ (template w v).Perm (band n) := by
  obtain ⟨n,hn,lo,h⟩ := table_form _ r
  refine ⟨n,lo,Nat.le_of_lt_succ (List.mem_range.mp hn),?_⟩
  change (w=part n ∧ v=part (n+1)) ∨ (w=part (n+1) ∧ v=part n) at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact List.Perm.refl _
  · exact List.perm_append_comm

private theorem band_nd : ∀ n ∈ List.range 10, 2 ≤ n → (band n).Nodup := by decide +kernel

/-- Occupied lines and the omitted coordinate force the centre to
lie far enough from both edges for the second-largest radius. -/
private theorem centre_bound {ts : List Nat} {i n : Nat} {c d : Int}
    (p : (d :: whole ts i c).Perm (band n)) :
    2*(n:Int)+16 ≤ c ∧ c ≤ 58-2*(n:Int) := by
  have bound (z : Int) (hz : z ∈ band n) : z=d ∨ (0 ≤ z+c ∧ z+c ≤ 74) := by
    rcases List.mem_cons.mp (p.symm.subset hz) with e|m
    · exact .inl e
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (mem_sub.mp m)
    have := (vacant_mem.mp (List.mem_filter.mp hu).1).1
    change (u:Int) = z+c at eq
    omega
  have := bound (2*n+16) (band_mem.mpr ⟨8,by decide,by omega⟩)
  have := bound (2*n+18) (band_mem.mpr ⟨9,by decide,by omega⟩)
  have := bound (-(2*n+16)) (band_mem.mpr ⟨8,by decide,by omega⟩)
  have := bound (-(2*n+18)) (band_mem.mpr ⟨9,by decide,by omega⟩)
  omega

structure Progressions (qs : List Cell) (n : Nat) (p₀ p₁ q d₀ d₁ e : Int) : Prop where
  lo : 2 ≤ n
  hi : n ≤ 9
  common : Common qs p₀ p₁ q d₀ d₁ e
  columnsEven : (d₀ :: xAxis qs 0 p₀).Perm (band n)
  columnsOdd : (d₁ :: xAxis qs 1 p₁).Perm (band n)
  rowsOdd : (e :: yAxis qs 1 q).Perm (band n)
  congruence : d₀%4=d₁%4

variable {qs : List Cell} {n : Nat} {p₀ p₁ q d₀ d₁ e : Int}

theorem Board.progressions (h : Board qs) :
    ∃ n p₀ p₁ q d₀ d₁ e, Progressions qs n p₀ p₁ q d₀ d₁ e := by
  obtain ⟨p₀,p₁,q,d₀,d₁,e,w,v,k,m⟩ := h.shapes
  obtain ⟨n,lo,hi,b⟩ := perm_band m.row
  exact ⟨n,p₀,p₁,q,d₀,d₁,e,lo,hi,m.common,m.x₀.trans b,m.x₁.trans b,m.y.trans b,
    m.common.same_residue h⟩

theorem Progressions.bounds (h : Progressions qs n p₀ p₁ q d₀ d₁ e) :
    (2*(n:Int)+16 ≤ p₀ ∧ p₀ ≤ 58-2*(n:Int)) ∧
    (2*(n:Int)+16 ≤ p₁ ∧ p₁ ≤ 58-2*(n:Int)) ∧
    (2*(n:Int)+16 ≤ q ∧ q ≤ 58-2*(n:Int)) :=
  ⟨centre_bound h.columnsEven, centre_bound h.columnsOdd, centre_bound h.rowsOdd⟩

theorem Progressions.holes (h : Progressions qs n p₀ p₁ q d₀ d₁ e) :
    d₀ ∈ band n ∧ d₁ ∈ band n ∧ e ∈ band n ∧
    d₀ ∉ xAxis qs 0 p₀ ∧ d₁ ∉ xAxis qs 1 p₁ ∧ e ∉ yAxis qs 1 q := by
  have nd := band_nd n (List.mem_range.mpr (Nat.lt_succ_of_le h.hi)) h.lo
  exact ⟨h.columnsEven.subset List.mem_cons_self,h.columnsOdd.subset List.mem_cons_self,
    h.rowsOdd.subset List.mem_cons_self,
    (List.nodup_cons.mp (h.columnsEven.symm.nodup nd)).1,
    (List.nodup_cons.mp (h.columnsOdd.symm.nodup nd)).1,
    (List.nodup_cons.mp (h.rowsOdd.symm.nodup nd)).1⟩

def Remaining (n : Nat) : Prop :=
  ∀ qs, Board qs → ∀ p₀ p₁ q d₀ d₁ e, ¬ Progressions qs n p₀ p₁ q d₀ d₁ e

theorem eight_cases : ExcludePattern ((19,19),(19,19)) ↔
    ∀ n, 2 ≤ n → n ≤ 9 → Remaining n := by
  rw [reduction]
  constructor
  · intro f _ _ _ qs h _ _ _ _ _ _ m
    exact f qs h _ _ _ _ _ _ m.common
  · intro f qs h _ _ _ _ _ _ _
    obtain ⟨n,p₀,p₁,q,d₀,d₁,e,m⟩ := h.progressions
    exact f n m.lo m.hi qs h _ _ _ _ _ _ m

end Queen75.Eq19
