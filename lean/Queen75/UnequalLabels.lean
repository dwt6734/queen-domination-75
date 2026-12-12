import Queen75.UnequalLabelTable

/-!
# IV.3. The forced central diagonals

The alternatives before the board-specific exclusions are a dense
central interval, divisibility by three, and the strip pattern.
All label directions use the same orientation as Centred.
-/
namespace Queen75.Unequal
open Queen75.ZI Forcing

variable {r u x y d s f g : List Int}

private theorem moved {r' u' : List Int}
    (cv : Cover r u d s) (a : r.Perm r') (b : u.Perm u') : Cover r' u' d s :=
  fun _ h _ k => cv _ (a.mem_iff.mpr h) _ (b.mem_iff.mpr k)

theorem Centred.labels (w : Centred r u x y d s f g)
    (a : ∃ R U X Y, (R,U,X,Y) ∈ shapes ∧ r.Perm R ∧ u.Perm U ∧ x.Perm X ∧ y.Perm Y) :
    Short (r++x) (u++y) (d++f) (s++g) ∨
    Many (fun z => z%3=0) (d++f) (s++g) ∨
    ∃ e k c, Pattern (r++x) (u++y) (d++f) (s++g) e k c := by
  obtain ⟨R,U,X,Y,mem,pr,pu,px,py⟩ := a
  have xu : Cover x u f g := by
    intro i hi j hj
    rcases w.two.first j hj i hi with m|m
    · obtain ⟨v,hv,e⟩ := List.mem_map.mp m
      left
      rwa [show j-i=v by omega]
    · right; rwa [Int.add_comm]
  have got := all_valid mem ⟨moved w.big pr pu,moved w.small px py⟩
    ⟨moved w.one.first pr py,moved xu px pu⟩ w.ld w.ls w.one.ld w.one.ls
  have hr := pr.append px
  have hu := pu.append py
  rcases got with ⟨⟨t,ht⟩,hm⟩|m|⟨e,k,c,h⟩
  · refine .inl ⟨⟨t,?_⟩,hm⟩
    intro z lo hi ne
    have v := ht z lo hi ne
    exact ⟨hr.mem_iff.mpr v.1,hu.mem_iff.mpr v.2⟩
  · exact .inr (.inl m)
  · exact .inr (.inr ⟨e,k,c,h.sign,h.range,h.endpoint,
      (hr.map (fun z => e*z)).trans h.x,(hu.map (fun z => e*z)).trans h.y,
      h.dif,h.sum,h.extra⟩)

end Queen75.Unequal
