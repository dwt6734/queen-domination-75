import Queen75.ThirdOdd

/-!
# Part III. Coupled supplies for the two opposite-colour grids

Every residue pair is read from the same two lists. A 10 by 10 equality
also forces both direction sizes to be odd.
-/
namespace Queen75.Third
open Queen75.Imbalance Queen75.ZI

def Rx (r d s : Nat) : Prop :=
    9 ≤ r → 18 ≤ d+s ∧ r+8 ≤ d+s ∧ (11 ≤ r → 20 ≤ d+s) ∧
      (r=10 → d+s=18 → d%2=1)

def Ty (t y n : Nat) : Prop :=
    0 < t → t+y ≤ n+2 ∧ (y=10 → 9≤t → 18≤n) ∧ (y=9 → t=10 → 18≤n) ∧
      (y=10 → 11≤t → 20≤n) ∧ (y=9 → 11≤t → 19≤n)

theorem part_cover {xs ys ds ss : List Int} (c : Cover xs ys ds ss) (x y d s : Int)
    (e : (y-x)%4=d%4) (f : (y+x)%4=s%4) :
    Cover (part4 xs x) (part4 ys y) (part4 ds d) (part4 ss s) := by
  have p := part4_cover c x y
  rw [part4_eq ds e,part4_eq ss f] at p
  exact p

private theorem rx {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (lx : xs.length=10) : Rx ys.length ds.length ss.length := by
  intro p
  obtain ⟨a,b,_,d,_,_,g⟩ := quota nx ny c (by omega) (by omega)
  exact ⟨b lx p,by omega,d lx,g lx⟩

private theorem ty_grid {xs ys ds ss : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (c : Cover xs ys ds ss) (ly : 9≤ys.length) : Ty xs.length ys.length (ds.length+ss.length) := by
  intro p
  obtain ⟨a,b,l,_,e,f,_⟩ := quota nx ny c p (by omega)
  exact ⟨a,l,fun _ t => b t ly,e,f⟩

private theorem rx_one {r d s d' s' : Nat} (l : d+d'=19) (l' : s+s'=19)
    (p : (d+s)%2=1) (a : Rx r d' s) (b : Rx r d s') (r9 : 9≤r) :
    r≤10 ∧ (d+1=s ∨ s+1=d) ∧ (r=10 → (d' + s=18 → d'%2=1) ∧ (d + s'=18 → d%2=1)) := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := a r9
  obtain ⟨b₁,b₂,b₃,b₄⟩ := b r9
  exact ⟨by omega,by omega,fun h => ⟨a₄ h,b₄ h⟩⟩

private theorem ty_one {t y z u v : Nat} (l : u+v=38)
    (ly : (y=10 ∧ z=9) ∨ (y=9 ∧ z=10)) (a : Ty t y u) (b : Ty t z v) :
    t≤10 ∧ (t=10 → 18≤u ∧ 18≤v) := by
  by_cases h : t=0
  · omega
  obtain ⟨_,a₂,a₃,a₄,a₅⟩ := a (by omega)
  obtain ⟨_,b₂,b₃,b₄,b₅⟩ := b (by omega)
  omega

private theorem ty_both {t w y z u v : Nat} (l : u+v=38) (p : u%2=1)
    (ly : (y=10 ∧ z=9) ∨ (y=9 ∧ z=10)) (lt : t+w=17 ∨ t+w=18)
    (a : Ty t y u) (b : Ty t z v) (c : Ty w y v) (d : Ty w z u) :
    t≤10 ∧ w≤10 ∧ (u=17 ∨ u=19 ∨ u=21) ∧ (t+w=18 → u=19) := by
  obtain ⟨f,g⟩ := ty_one l ly a b
  obtain ⟨h,k⟩ := ty_one (by omega : v+u=38) ly c d
  refine ⟨f,h,?_,?_⟩
  · have a₁ := (a (by omega)).1
    have b₁ := (b (by omega)).1
    have c₁ := (c (by omega)).1
    have d₁ := (d (by omega)).1
    clear a b c d k g
    omega
  · intro m
    by_cases t10 : t=10
    · obtain ⟨gu,gv⟩ := g t10
      omega
    by_cases w10 : w=10
    · obtain ⟨gv,gu⟩ := k w10
      omega
    have mt : 9 ≤ t := by omega
    have mw : 9 ≤ w := by omega
    rcases ly with ⟨y10,_⟩|⟨_,z10⟩
    · have gu := (a (by omega)).2.1 y10 mt
      have gv := (c (by omega)).2.1 y10 mw
      omega
    · have gv := (b (by omega)).2.1 z10 mt
      have gu := (d (by omega)).2.1 z10 mw
      omega

variable {qs : List Cell} {i j : Nat} {a : Int}

def U (qs : List Cell) (i j : Nat) (a : Int) := (part4 (D qs i j a) 1).length
def V (qs : List Cell) (i j : Nat) (a : Int) := (part4 (S qs i j a) 1).length

theorem Start.odd_T (b : Start qs i j a) (o : OddType qs i j a) :
    (part4 (T qs i a) 0).length≤10 ∧ (part4 (T qs i a) 2).length≤10 ∧
    (U qs i j a + V qs i j a = 17 ∨ U qs i j a + V qs i j a = 19 ∨
      U qs i j a + V qs i j a = 21) ∧
    ((T qs i a).length=18 → U qs i j a+V qs i j a=19) := by
  have nt : (T qs i a).Nodup := shifted_nd _ _ _
  have ny : (Y qs j).Nodup := shifted_nd _ _ _
  obtain ⟨d,s,p⟩ := b.odd_labels o
  have ly := b.odd_Y o
  have lt := b.tl
  have te : (part4 (T qs i a) 0).length + (part4 (T qs i a) 2).length = (T qs i a).length :=
    part4_total 0 (fun x hx => by rw [b.tp _ hx,o.1]; decide)
  have r := ty_both (by omega :
      (part4 (D qs i j a) 1).length + (part4 (S qs i j a) 1).length +
      ((part4 (D qs i j a) 3).length + (part4 (S qs i j a) 3).length)=38)
    p ly (show (part4 (T qs i a) 0).length + (part4 (T qs i a) 2).length = 17 ∨
      (part4 (T qs i a) 0).length + (part4 (T qs i a) 2).length = 18 by omega)
    (ty_grid (part4_nd nt _) (part4_nd ny _) (part_cover b.ty 0 1 1 1 rfl rfl) (by omega))
    (ty_grid (part4_nd nt _) (part4_nd ny _) (part_cover b.ty 0 3 3 3 rfl rfl) (by omega))
    (ty_grid (part4_nd nt _) (part4_nd ny _) (part_cover b.ty 2 1 3 3 rfl rfl) (by omega))
    (ty_grid (part4_nd nt _) (part4_nd ny _) (part_cover b.ty 2 3 1 1 rfl rfl) (by omega))
  rw [te] at r
  exact r

theorem Start.odd_R (b : Start qs i j a) (o : OddType qs i j a) :
    (part4 (R qs j) 0).length + (part4 (R qs j) 2).length=18 ∧
    (part4 (R qs j) 0).length ≤ 10 ∧ (part4 (R qs j) 2).length ≤ 10 ∧
    (U qs i j a + 1 = V qs i j a ∨ V qs i j a + 1 = U qs i j a) ∧
    ((part4 (R qs j) 0).length ≠ 9 → U qs i j a+V qs i j a=19) := by
  have nx : (X qs i a).Nodup := b.ax.nd
  have nr : (R qs j).Nodup := shifted_nd _ _ _
  obtain ⟨x,y⟩ := b.odd_X o
  obtain ⟨d,s,p⟩ := b.odd_labels o
  have r : (part4 (R qs j) 0).length + (part4 (R qs j) 2).length=18 :=
    (part4_total 0 b.rp).trans b.rl
  have h := rx_one d s p
    (rx (part4_nd nx _) (part4_nd nr _) (part_cover b.xr 1 0 3 1 rfl rfl) x)
    (rx (part4_nd nx _) (part4_nd nr _) (part_cover b.xr 3 0 1 3 rfl rfl) y)
  have k := rx_one d s p
    (rx (part4_nd nx _) (part4_nd nr _) (part_cover b.xr 3 2 3 1 rfl rfl) y)
    (rx (part4_nd nx _) (part4_nd nr _) (part_cover b.xr 1 2 1 3 rfl rfl) x)
  have u := (b.odd_T o).2.2.1
  unfold U V at *
  by_cases t : 9 ≤ (part4 (R qs j) 0).length
  · obtain ⟨a₁,b₁,c₁⟩ := h t
    exact ⟨r,a₁,by omega,b₁,by omega⟩
  · obtain ⟨a₁,b₁,c₁⟩ := k (by omega)
    exact ⟨r,by omega,a₁,b₁,by omega⟩

end Queen75.Third
