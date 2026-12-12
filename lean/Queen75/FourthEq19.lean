import Queen75.FourthSpread
import Queen75.Eq19Reduction
namespace Queen75.Eq19
open Spacing ZI

private theorem gap_bound (n : Nat) (lo : 2 ≤ n) (t d : Int)
    (odd : t%2=1)
    (h : ∀ x ∈ band n, ∀ y ∈ band n, x=d ∨ y=d ∨ (x+t).natAbs ≤ (y+t).natAbs+22) :
    -3 ≤ t ∧ t ≤ 3 := by
  let k := 2*(n:Int)
  have hk : 4 ≤ k := by unfold k; omega
  have p : k+18 ∈ band n := band_mem.mpr ⟨9,by decide,by unfold k; omega⟩
  have q : k+16 ∈ band n := band_mem.mpr ⟨8,by decide,by unfold k; omega⟩
  have u : -k ∈ band n := band_mem.mpr ⟨0,by decide,by unfold k; omega⟩
  have v : -k-2 ∈ band n := band_mem.mpr ⟨1,by decide,by unfold k; omega⟩
  have p' : -(k+18) ∈ band n := band_mem.mpr ⟨9,by decide,by unfold k; omega⟩
  have q' : -(k+16) ∈ band n := band_mem.mpr ⟨8,by decide,by unfold k; omega⟩
  have u' : k ∈ band n := band_mem.mpr ⟨0,by decide,by unfold k; omega⟩
  have v' : k+2 ∈ band n := band_mem.mpr ⟨1,by decide,by unfold k; omega⟩
  constructor
  · have := h _ p' _ u'
    have := h _ q' _ u'
    have := h _ p' _ v'
    omega
  · have := h _ p _ u
    have := h _ q _ u
    have := h _ p _ v
    omega

theorem close_centres {qs : List Cell} {n : Nat} {p₀ p₁ q d₀ d₁ e : Int}
    (h : Board qs) (b : Progressions qs n p₀ p₁ q d₀ d₁ e)
    (kd₀ : Large.kernelLabels ⊆ diff qs 0 p₀ q) (ks₀ : Large.kernelLabels ⊆ plus qs 0 p₀ q) :
    -3 ≤ p₀-p₁ ∧ p₀-p₁ ≤ 3 := by
  obtain ⟨hp,hr,hq⟩ := b.common.parity
  have cov := Imbalance.translate_grid (h.grid 1 0) p₀ q
  have c : Cover (xAxis qs 1 p₀) (yAxis qs 0 q) (diff qs 0 p₀ q) (plus qs 0 p₀ q) := by
    simpa only [xAxis,yAxis,whole,Large.sub,Large.axis,List.map_map,Function.comp_def,
      diff,plus,tint,Four.cols,Four.rows,shift] using cov
  have len : (tint qs 0).length = 19 := h.size _ (by decide)
  have sp := Large.spread c (whole_nd ..) ((whole_length ..).trans (h.y 0 (by decide)))
    (by intro z hz; have := whole_parity hz; omega)
    (by intro z hz; have := whole_parity hz; omega)
    (by simp [diff,Spacing.D,len]) (by simp [plus,Spacing.S,len]) kd₀ ks₀
  have m (x : Int) (hx : x ∈ band n) (ne : x≠d₁) : x+(p₁-p₀) ∈ xAxis qs 1 p₀ := by
    rw [xAxis,whole_shift _ _ _ p₁]
    exact List.mem_map_of_mem ((List.mem_cons.mp (b.columnsOdd.symm.subset hx)).resolve_left ne)
  have := gap_bound n b.lo (p₁-p₀) d₁ (by omega) (by
    intro x hx y hy
    by_cases x' : x=d₁
    · exact .inl x'
    by_cases y' : y=d₁
    · exact .inr (.inl y')
    exact .inr (.inr (sp _ (m _ hx x') _ (m _ hy y'))))
  omega

end Queen75.Eq19
