import Queen75.Eq19Core
import Queen75.Eq19Near
import Queen75.FourthEq19

/-!
# Exclusion of four nineteen-element vacancy classes

Each colour has seventeen specified labels in both directions.
The complementary grid forces the two column centres to be close.
The total coordinate cost of the queens is then at least 6610 by
the repeated-column and repeated-row constraints, whereas the four
sets of labels give an upper bound of 6400.
-/
namespace Queen75.Eq19

theorem Board.impossible {qs : List Cell} (h : Board qs) : False := by
  obtain ⟨a₀,x₀⟩ := major (qs.map Prod.fst) 0 (by decide)
  obtain ⟨a₁,x₁⟩ := major (qs.map Prod.fst) 1 (by decide)
  obtain ⟨b,y⟩ := major (qs.map Prod.snd) 1 (by decide)
  have m := h.pair x₀ y
  have m' := h.pair x₁ y
  obtain ⟨p₀,q,d₀,e,hp,hq,h₀,hy,m₀,g₀⟩ := Pair.matched h m
  obtain ⟨p₁,q',d₁,e',hr,hq',h₁,_,m₁,g₁⟩ := Pair.matched h m'
  have eq : q'=q := by omega
  subst q'
  have := g₀.sums.2
  have := g₁.sums.2
  have eq : e'=e := by omega
  subst e'
  have c : Common qs p₀ p₁ q d₀ d₁ e := ⟨⟨h₀,h₁,hy⟩,⟨m₀,m₁⟩,g₀,g₁⟩
  obtain ⟨w,v,k,r,_,tx⟩ := m.identify h hp hq g₀.sums.1
  have ty := g₀.equal.symm.trans tx
  have tz := g₁.equal.trans ty
  obtain ⟨kd₀,ks₀⟩ := m.core_labels h hp hq h₀ r tx g₀.sums.1
  obtain ⟨kd₁,ks₁⟩ := m'.core_labels h hr hq h₁ r tz g₁.sums.1
  obtain ⟨n,lo,hi,pb⟩ := perm_band r
  have prog : Progressions qs n p₀ p₁ q d₀ d₁ e :=
    ⟨lo,hi,c,tx.trans pb,tz.trans pb,ty.trans pb,c.same_residue h⟩
  exact near_impossible h kd₀ ks₀ kd₁ ks₁ (close_centres h prog kd₀ ks₀)

theorem exclude : ExcludePattern ((19,19),(19,19)) := by
  intro qs ok hk hp dom
  exact (orient ok hk hp dom).elim Board.impossible Board.impossible

end Queen75.Eq19
