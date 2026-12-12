import Queen75.Rect39Obstruction

/-!
# Transport and orientation of the aligned grid

Translation is applied simultaneously to the row and label lists.
Reversing the columns exchanges the second-colour diagonal lists,
preserves X by symmetry and reverses the repeated-column offsets.
-/
namespace Queen75.Rect39
open Queen75.Imbalance Queen75.ZI
open Queen75.Even (sq)
set_option maxHeartbeats 2000000
variable {X T Y R H J K : List Int}

def sub (l : List Int) (t : Int) := l.map (·-t)

theorem sub_sum (l : List Int) (t : Int) :
    (sub l t).sum = l.sum - (l.length:Int)*t := by
  have h := (Full.sq_translation l (-t)).1
  simpa only [sub,Int.sub_eq_add_neg,Int.mul_neg] using h

private theorem sub_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) (t : Int) :
    Cover xs (sub ys t) (sub ds t) (sub ss t) := by
  intro x hx y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  rcases c x hx r hr with h|h
  · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,h,by omega⟩)

private theorem sub_nd {l : List Int} (n : l.Nodup) (t : Int) : (sub l t).Nodup := by
  rw [sub,List.Nodup,List.pairwise_map]
  exact n.imp (by intros; omega)

theorem Grid.shifted (g : Grid X T Y R H J K) (t : Int) :
    Grid X T (sub Y t) (sub R t) (sub H t) (sub J t) (sub K t) := by
  have l (v : List Int) : (sub v t).length=v.length := List.length_map _
  refine ⟨g.nx,g.nt,sub_nd g.ny t,sub_nd g.nr t,sub_nd g.nh t,
    g.lx,g.lt,(l _).trans g.ly,(l _).trans g.lr,(l _).trans g.lh,(l _).trans g.lj,
    (l _).trans g.lk,g.xx,g.sx,sub_cover g.xy t,sub_cover g.tr t,
    sub_cover g.xr t,sub_cover g.ty t,g.px,?_,g.bx⟩
  obtain ⟨p,py,pr⟩ := g.py
  refine ⟨(p-t)%2,?_,?_⟩
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    have := py _ hs
    omega
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    have := pr _ hs
    omega

private theorem Grid.reversed (g : Grid X T Y R H J K) :
    Grid X (T.map Neg.neg) Y R H K J := by
  have n : (T.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact g.nt.imp (by intro x y n; change -x ≠ -y; omega)
  refine ⟨g.nx,n,g.ny,g.nr,g.nh,g.lx,by rw [List.length_map,g.lt],g.ly,g.lr,
    g.lh,g.lk,g.lj,g.xx,g.sx,g.xy,reflect_cover g.tr,?_,reflect_cover g.ty,?_,g.py,g.bx⟩
  · intro x hx y hy
    simpa only [Int.sub_neg,← Int.sub_eq_add_neg] using (g.xr (-x) (g.xx x hx) y hy).symm
  · obtain ⟨p,px,pt⟩ := g.px
    refine ⟨p,px,?_⟩
    intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    have := pt _ hs
    omega

private theorem reverse_sums (l : List Int) :
    (l.map Neg.neg).sum = -l.sum ∧ sq (l.map Neg.neg)=sq l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [sq,List.map_cons,List.sum_cons,Int.neg_mul_neg] at ih ⊢
    exact ⟨by omega,by omega⟩

theorem Grid.aligned_impossible (g : Grid X T Y R H J K)
    {a t p q u : Int} (ac : -18 ≤ a ∧ a ≤ 18) (hc : -37 ≤ -Y.sum ∧ -Y.sum ≤ 37)
    (hp : -37 ≤ p ∧ p ≤ 37) (hq : -37 ≤ q ∧ q ≤ 37)
    (su : p+q = 77*a+T.sum+u) (nz : u≠0)
    (r0 : R.sum=0) (h0 : H.sum=0) (jv : J.sum+u= -Y.sum-75*t)
    (diff : K.sum-J.sum=2*u) (vne : J.sum+u ≠ 0)
    (alt : T.sum=K.sum-Y.sum ∨ T.sum=Y.sum-J.sum)
    (energy : 2*(sq X + sq T + sq Y + sq R + sq H) + sq J + sq K =
      2*(70300+75*(a*a+t*t)+(p-a)*(p-a)+(q-a)*(q-a))) : False := by
  rcases alt with ha|ha
  · have c : Centred X T Y R H J K u := ⟨g,r0,h0,by omega,by omega,nz,by omega⟩
    exact c.impossible (t:=t) ac hc hp hq su (by omega) energy
  obtain ⟨m,n⟩ := reverse_sums T
  have c : Centred X (T.map Neg.neg) Y R H K J (-u) :=
    ⟨g.reversed,r0,h0,by omega,by omega,by omega,by omega⟩
  apply c.impossible (a:=-a) (t:=t) (p:=-p) (q:=-q) (by omega) hc (by omega) (by omega)
    (by omega) (by omega)
  rw [n]
  calc
    _ = 2*(sq X + sq T + sq Y + sq R + sq H) + sq J + sq K := by omega
    _ = _ := by rw [energy]; int_ring

end Queen75.Rect39
