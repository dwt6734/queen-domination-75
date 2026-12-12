import Queen75.DoubleSound
import Queen75.NineCases

namespace Queen75.Double
open Queen75.Radii

theorem Checked.certificate {Z T R K D S : List Int} {p : Int} {zs ks : List Nat}
    {M : Nat} (ck : Checked (zs,ks)) (g : Grid Z T R K D S p)
    (pz : Z.Perm (signs zs)) (pk : K.Perm (0 :: signs ks))
    (mx : Top T R M) (width : ∀ x ∈ T, ∀ y ∈ T, x-y ≤ 74) :
    ∃ c : Cert, c.check zs ks = true ∧ T ⊆ c.xs ∧ R ⊆ c.ys := by
  obtain ⟨m,l,cond⟩ := g.params pz mx
  obtain ⟨sr,st,lr,lt⟩ := g.supports pk mx
  have w := narrow width g.nt g.lt mx st
  have ne : needed zs ks M := by
    simp only [needed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
    exact ⟨⟨⟨⟨l,cond⟩,lr⟩,lt⟩,w⟩
  obtain ⟨cs,ok,cover⟩ := ck
  change covered zs ks cs = true at cover
  have hc := List.all_eq_true.mp cover M m
  simp only [ne,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,List.contains_iff_mem] at hc
  obtain ⟨c,hc,tx,ry⟩ := hc
  exact ⟨c,List.all_eq_true.mp ok _ hc,fun t h => tx t (st h),fun r h => ry r (sr h)⟩

theorem Board.reject (checks : ∀ zk ∈ table, Checked zk)
    {qs : List Cell} {i j : Nat} {a b : Int} (d : Board qs i j a b) : False := by
  obtain ⟨zs,ks,h,pz,pk⟩ := d.grid.cases
  rcases d.grid.orient with ⟨M,t,g⟩|⟨M,t,g⟩
  · obtain ⟨c,hc,sub⟩ := (checks _ h).certificate g pz pk t d.width.1
    exact c.excludes d pz pk hc (.inl sub)
  · obtain ⟨c,hc,sub⟩ := (checks _ h).certificate g pz pk t d.width.2
    exact c.excludes d pz pk hc (.inr sub)

theorem exclusion (checks : ∀ zk ∈ table, Checked zk)
    {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs) (len : qs.length = 38)
    (x : vc qs 0 = 20 ∨ vc qs 1 = 20) (y : vr qs 0 = 20 ∨ vr qs 1 = 20) : False := by
  have h := balanced38 ok dom len
  have ⟨_,_,x0,_,x1,_,y0,_,y1,_⟩ := h
  have choose (f : Nat → Nat) (e : f 0 = 20 ∨ f 1 = 20) (h0 : 17 ≤ f 0) (h1 : 17 ≤ f 1) :
      ∃ i, i ≤ 1 ∧ f i = 20 ∧ 17 ≤ f (1-i) := by
    rcases e with z|z
    · exact ⟨0,by decide,z,h1⟩
    · exact ⟨1,by decide,z,h0⟩
  obtain ⟨i,hi,xi,xt⟩ := choose (vc qs) x x0 x1
  obtain ⟨j,hj,yj,yr⟩ := choose (vr qs) y y0 y1
  obtain ⟨a,b,d⟩ := setup ok dom h hi hj xi yj xt yr
  exact Board.reject checks d

end Queen75.Double
