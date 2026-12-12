import Queen75.FourthLPSupport
import Queen75.FourthLPDual

/-!
# Orientation of the common endpoint pairs

Given one of four canonical pairs, either orientation of either
diagonal list is possible. Transposition and reflection of the second
coordinate suffice to normalize both orientations on the vacancy grid.
-/
namespace Queen75.FourthLP
open Queen75.Large

structure Tests (a : Nat) : Prop where
  one : Checked a 18 (-18)
  two : Checked a (2*(a:Int)-18) (-(2*(a:Int)-18))
  three : Checked a 18 (2*(a:Int)-18)
  four : Checked a 18 (-(2*(a:Int)-18))

private theorem Range.neg {a : Nat} {ts : List Int} (t : Range a ts) :
    Range a (ts.map Neg.neg) := by
  constructor
  · rw [List.Nodup,List.pairwise_map]
    apply t.nd.imp
    intro x y ne h
    apply ne
    change -x = -y at h
    omega
  · simpa using t.len
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have := t.bound _ hu
    omega

private theorem pos_hit {s : List Int} {e f z : Int}
    (p : s.Perm (kernelLabels ++ [e,f])) (h : z ∈ s) : hit e f z := by
  rcases List.mem_append.mp (p.subset h) with m|m
  · have lim : ∀ x ∈ kernelLabels, x.natAbs ≤ 16 := by decide +kernel
    exact .inl (lim _ m)
  · exact .inr (by simpa using m)

private theorem neg_hit {s : List Int} {e f z : Int}
    (p : s.Perm (kernelLabels ++ [-e,-f])) (h : z ∈ s) : hit e f (-z) := by
  have := pos_hit p h
  unfold hit at *
  omega

private theorem pair {s : List Int} {e f x y : Int}
    (p : s.Perm (kernelLabels ++ [x,y])) (ne : e ≠ f)
    (he : e ∈ [x,y]) (hf : f ∈ [x,y]) : s.Perm (kernelLabels ++ [e,f]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he hf
  apply p.trans
  apply List.Perm.append_left
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · contradiction
  · exact .refl _
  · exact .swap _ _ _
  · contradiction

private def Signed (d : List Int) (e f : Int) : Prop :=
  d.Perm (kernelLabels ++ [e,f]) ∨ d.Perm (kernelLabels ++ [-e,-f])

private theorem unsigned {s : List Int} {e f x y : Int}
    (p : s.Perm (kernelLabels ++ [x,y])) (ne : e ≠ f)
    (h : (e ∈ [x,y] ∧ f ∈ [x,y]) ∨ (-e ∈ [x,y] ∧ -f ∈ [x,y])) : Signed s e f :=
  h.imp (fun m => pair p ne m.1 m.2) (fun m => pair p (by omega) m.1 m.2)

private def Supports (a : Nat) (ts rs d s : List Int) : Prop :=
  ∃ c : Trial, ∃ e f g h : Int, c.check a e.natAbs f.natAbs = true ∧
    d.Perm (kernelLabels ++ [e,f]) ∧ s.Perm (kernelLabels ++ [g,h]) ∧
    g.natAbs=e.natAbs ∧ h.natAbs=f.natAbs ∧
    ((ts ⊆ c.xs ∧ (rs ⊆ c.ys ∨ rs.map Neg.neg ⊆ c.ys)) ∨
     (rs ⊆ c.xs ∧ (ts ⊆ c.ys ∨ ts.map Neg.neg ⊆ c.ys)))

private theorem orient {a : Nat} {ts rs d s : List Int}
    (t : Range a ts) (r : Range a rs) (cov : ZI.Cover ts rs d s)
    {e f : Int} (ck : Checked a e f) (pd : Signed d e f) (ps : Signed s e f) :
    Supports a ts rs d s := by
  rcases pd with p|p <;> rcases ps with q|q
  · have aux (x : Int) (hx : x ∈ ts) (y : Int) (hy : y ∈ rs) :
        hit e f (y-x) ∨ hit e f (y+x) :=
      (cov x hx y hy).imp (pos_hit p) (pos_hit q)
    obtain ⟨c,ok,st,sr⟩ := supports t r aux ck
    exact ⟨c,e,f,e,f,ok,p,q,rfl,rfl,.inl ⟨st,.inl sr⟩⟩
  · have aux (y : Int) (hy : y ∈ rs) (u : Int) (hu : u ∈ ts.map Neg.neg) :
        hit e f (u-y) ∨ hit e f (u+y) := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      rw [show -x-y = -(y+x) by omega,show -x+y = y-x by omega]
      exact ((cov x hx y hy).imp (pos_hit p) (neg_hit q)).symm
    obtain ⟨c,ok,sr,st⟩ := supports r t.neg aux ck
    exact ⟨c,e,f,-e,-f,ok,p,q,by simp,by simp,.inr ⟨sr,.inr st⟩⟩
  · have aux (y : Int) (hy : y ∈ rs) (x : Int) (hx : x ∈ ts) :
        hit e f (x-y) ∨ hit e f (x+y) := by
      rw [show x-y = -(y-x) by omega,show x+y = y+x by omega]
      exact (cov x hx y hy).imp (neg_hit p) (pos_hit q)
    obtain ⟨c,ok,sr,st⟩ := supports r t aux ck
    exact ⟨c,-e,-f,e,f,by simpa using ok,p,q,by simp,by simp,.inr ⟨sr,.inl st⟩⟩
  · have aux (x : Int) (hx : x ∈ ts) (u : Int) (hu : u ∈ rs.map Neg.neg) :
        hit e f (u-x) ∨ hit e f (u+x) := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      rw [show -y-x = -(y+x) by omega,show -y+x = -(y-x) by omega]
      exact ((cov x hx y hy).imp (neg_hit p) (neg_hit q)).symm
    obtain ⟨c,ok,st,sr⟩ := supports t r.neg aux ck
    exact ⟨c,-e,-f,-e,-f,by simpa using ok,p,q,rfl,rfl,.inl ⟨st,.inr sr⟩⟩

theorem choose {a : Nat} {ts rs : List Int} {d s : List Int}
    (ha : a ∈ bandEnds) (test : Tests a) (t : Range a ts) (r : Range a rs)
    (cov : ZI.Cover ts rs d s) {d₁ d₂ s₁ s₂ : Int}
    (pd : d.Perm (kernelLabels ++ [d₁,d₂])) (ps : s.Perm (kernelLabels ++ [s₁,s₂]))
    (common : Outer.Common (2*(a:Int)-18) [d₁,d₂] [s₁,s₂]) :
    ∃ c : Trial, ∃ e f g h : Int, c.check a e.natAbs f.natAbs = true ∧
      d.Perm (kernelLabels ++ [e,f]) ∧ s.Perm (kernelLabels ++ [g,h]) ∧
      g.natAbs=e.natAbs ∧ h.natAbs=f.natAbs ∧
      ((ts ⊆ c.xs ∧ (rs ⊆ c.ys ∨ rs.map Neg.neg ⊆ c.ys)) ∨
       (rs ⊆ c.xs ∧ (ts ⊆ c.ys ∨ ts.map Neg.neg ⊆ c.ys))) := by
  have large : 18 < 2*(a:Int)-18 := by simp [bandEnds] at ha; omega
  rcases common with ⟨a,b,e,f⟩|⟨a,b,e,f⟩|⟨u,v⟩|⟨u,v⟩
  · exact orient t r cov test.one (.inl (pair pd (by decide) a b)) (.inl (pair ps (by decide) e f))
  · exact orient t r cov test.two (.inl (pair pd (by omega) a b)) (.inl (pair ps (by omega) e f))
  · exact orient t r cov test.three (unsigned pd (by omega) u) (unsigned ps (by omega) v)
  · exact orient t r cov test.four (unsigned pd (by omega) (by simpa only [Int.neg_neg] using u))
      (unsigned ps (by omega) (by simpa only [Int.neg_neg] using v))

open Queen75.Four

private theorem range_of {ts : List Nat} {A i j : Nat} {m p : Int} (ha : A ∈ bandEnds)
    (ij : i+j=1) (pi : p%2=i)
    (mx : (Z A).Perm (m :: sub (axis (Spacing.linesOf ts i)) p))
    (len : (Spacing.linesOf ts j).length=18 ∨ (Spacing.linesOf ts j).length=19) :
    Range A (sub (axis (Spacing.linesOf ts j)) p) := by
  refine ⟨sub_nd (axis_nd (lines_nodup _ _)) _,?_,?_⟩
  · simpa only [sub,axis,List.length_map] using len
  · intro t ht
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (mem_sub.mp ht)
    have := lines_parity _ _ _ hx
    have := (vacant_mem.mp (List.mem_filter.mp hx).1).1
    have := centre ha mx
    have : A%2=0 := by simp [bandEnds] at ha; omega
    change (x:Int) = t+p at e
    omega

theorem ranges {qs : List Cell} {i j A : Nat} {p q m n : Int} (sel : SelectedGrid qs i j)
    (pi : p%2=i) (qj : q%2=j) (hA : A ∈ bandEnds)
    (mx : (Z A).Perm (m :: sub (axis (cols qs i)) p))
    (my : (Z A).Perm (n :: sub (axis (rows qs j)) q)) :
    Range A (sub (axis (cols qs j)) p) ∧ Range A (sub (axis (rows qs i)) q) := by
  have ij := sel.opposite
  refine ⟨range_of hA ij pi mx ?_,range_of hA (i:=j) (j:=i) (by omega) qj my ?_⟩
  · change vc qs j=18 ∨ vc qs j=19
    rcases sel.profile with a|a|a <;> omega
  · change vr qs i=18 ∨ vr qs i=19
    rcases sel.profile with a|a|a <;> omega

end Queen75.FourthLP
