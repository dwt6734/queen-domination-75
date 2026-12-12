import Queen75.UnequalFrame

namespace Queen75.Unequal
open Queen75.ZI

structure Centred (r u x y d s f g : List Int) : Prop where
  one : Single r y f g
  two : Single u x (f.map Neg.neg) g
  big : Cover r u d s
  small : Cover x y d s
  ld : d.length = 9
  ls : s.length = 11
  sr : r.sum = 0
  su : u.sum = 0
  pr : ∀ v ∈ r, ∀ w ∈ r, v%2=w%2 ∧ v-w≤36
  pu : ∀ v ∈ u, ∀ w ∈ u, v%2=w%2 ∧ v-w≤36
  par : ∃ z : Int, (∀ i ∈ r++u, i%2=z) ∧ (∀ i ∈ x++y, i%2=1-z)
  pf : ∀ i ∈ f++g, i%2=1
  wr : ∀ i ∈ r++x, ∀ j ∈ r++x, i-j≤37
  wu : ∀ i ∈ u++y, ∀ j ∈ u++y, i-j≤37

variable {r u x y d s f g : List Int} {a b p q : Int}

private theorem slim (w : width (r++x)) (cr : congr r a) (cx : congr x (a+2)) (h : (p-a)%2=0) :
    ∀ i ∈ half r p ++ half x p, ∀ j ∈ half r p ++ half x p, i-j ≤ 37 := by
  have v (t : Int) (ht : t ∈ half r p ++ half x p) : 2*t+p ∈ r++x := by
    rw [List.mem_append,← half.mem cr h,← half.mem cx (show (p-(a+2))%2=0 by omega)]
    exact List.mem_append.mp ht
  intro i hi j hj
  have := w _ (v _ hi) _ (v _ hj)
  omega

private theorem side (w : width (r++x)) (cr : congr r a) (hp : (p-a)%2=0) :
    ∀ i ∈ half r p, ∀ j ∈ half r p, i%2=j%2 ∧ i-j≤36 := by
  intro i hi j hj
  have i' := (half.mem cr hp).mp hi
  have j' := (half.mem cr hp).mp hj
  have := cr _ i'
  have := cr _ j'
  have := w _ (List.mem_append.mpr (.inl i')) _ (List.mem_append.mpr (.inl j'))
  omega

theorem Raw.centre (w : Raw r u x y d s f g a b)
    (mr : r.sum=10*p) (mu : u.sum=10*q) (hp : (p-a)%2=0) (hq : (q-b)%2=0)
    (z : (p-a)%4=(q-b)%4) :
    Centred (half r p) (half u q) (half x p) (half y q)
      (half d (q-p)) (half s (q+p)) (half f (q-p)) (half g (q+p)) := by
  have hx : (p-(a+2))%2=0 := by omega
  have hy : (q-(b+2))%2=0 := by omega
  have h₁ := half.cover w.one.first w.cr w.cy hp hy
  have h₂ := half.cover w.two.first w.cu w.cx hq hx
  have flip : half (f.map Neg.neg) (p-q) = (half f (q-p)).map Neg.neg := by
    simp only [half,List.map_map]
    apply List.map_congr_left
    intro t ht
    have := w.cf _ ht
    simp only [Function.comp_apply]
    omega
  rw [flip,Int.add_comm p q] at h₂
  have l₁ := w.one
  have l₂ := w.two
  refine ⟨⟨half.nd w.cr hp l₁.nx,half.nd w.cy hy l₁.ny,by simpa [half] using l₁.lx,
    by simpa [half] using l₁.ly,by simpa [half] using l₁.ld,by simpa [half] using l₁.ls,h₁⟩,
    ⟨half.nd w.cu hq l₂.nx,half.nd w.cx hx l₂.ny,by simpa [half] using l₂.lx,
    by simpa [half] using l₂.ly,by simpa [half] using l₁.ld,by simpa [half] using l₁.ls,h₂⟩,
    half.cover w.big w.cr w.cu hp hq,half.cover w.small w.cx w.cy hx hy,
    by simpa [half] using w.ld,by simpa [half] using w.ls,?_,?_,side w.wr w.cr hp,
    side w.wu w.cu hq,⟨((a-p)/2)%2,?_,?_⟩,?_,slim w.wr w.cr w.cx hp,slim w.wu w.cu w.cy hq⟩
  · have v := half.total w.cr hp
    rw [mr,l₁.lx] at v
    omega
  · have v := half.total w.cu hq
    rw [mu,l₂.lx] at v
    omega
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · have := w.cr _ ((half.mem w.cr hp).mp h); omega
    · have := w.cu _ ((half.mem w.cu hq).mp h); omega
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · have := w.cx _ ((half.mem w.cx hx).mp h); omega
    · have := w.cy _ ((half.mem w.cy hy).mp h); omega
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      have := w.cf _ ht
      omega
    · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      have := w.cg _ ht
      omega

end Queen75.Unequal
