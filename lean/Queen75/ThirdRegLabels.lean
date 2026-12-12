import Queen75.ThirdRegLabelsSmall

/-!
# Part III. Labels for the regular odd branch

The other product supplies the missing central label. Completing the
square in both possible ways then gives the common seventeen labels.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI OddSquare
variable {qs : List Cell} {i j : Nat} {a q h z r d s A : Int}

private theorem common_cover (b : Start qs i j a) (q : Int) :
    Cover (X qs i a) ((Y qs j).map (·-q)) (Hb qs i j a q) (Hb qs i j a q) := by
  rw [shift_H]
  intro x hx y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  rcases b.ax.cover j _ hx _ ht with m|m
  · exact .inl (List.mem_map.mpr ⟨_,m,by omega⟩)
  · exact .inr (List.mem_map.mpr ⟨_,m,by omega⟩)

private theorem zero_label (b : Start qs i j a) (o : OddType qs i j a) (pq : q%2=0)
    (py : (X qs i a).Perm (h :: (Y qs j).map (·-q))) : 0 ∈ Hb qs i j a q := by
  let Y' := (Y qs j).map (·-q)
  let K := Hb qs i j a q
  have lk : K.length=19 := by rw [show K=Hb qs i j a q by rfl,shift_H,List.length_map,b.hl]
  have nx : (X qs i a).Nodup := b.ax.nd
  have ny : Y'.Nodup := (List.nodup_cons.mp (py.nodup nx)).2
  have ly : Y'.length=19 := by simp [Y',b.yl]
  by_cases hm : 0 ∈ K
  · exact hm
  exfalso
  have nd : (Y'.map (fun t => t+t)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact ny.imp (by intros; omega)
  have sub : Y'.map (fun t => t+t) ⊆ K := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    have m := common_cover b q t (py.symm.subset (List.mem_cons_of_mem _ ht)) t ht
    rw [Int.sub_self] at m
    exact m.resolve_left hm
  have all := (Large.perm_of_subset nd sub (by rw [List.length_map,ly,lk])).symm
  have p (t : Int) (mt : t ∈ K) : t%4=2 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (all.subset mt)
    have px := (b.xb _ (py.symm.subset (List.mem_cons_of_mem _ hu))).2.2.trans o.1
    omega
  have lt := b.tl
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by omega : 0<(T qs i a).length)
  have tx := b.tp _ hx
  have := o.1
  obtain ⟨l,u,v,_⟩ := b.odd_R o
  have rpos : 0 < (part4 (R qs j) (x+q)).length := by
    rcases (show (x+q)%4=0%4 ∨ (x+q)%4=2%4 by omega) with e|e <;>
      rw [part4_eq _ e] <;> omega
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos rpos
  obtain ⟨my,ey⟩ := part4_mem.mp hy
  have extra (u : Int) (hu : u ∈ H qs i j a) : (u-q)%4=2 :=
    p _ (by unfold K; rw [shift_H]; exact List.mem_map_of_mem hu)
  rcases b.tr x hx y my with m|m <;> have := extra _ m <;> omega

private theorem sym_add (B : List Int) (sB : Symmetric B) (t : Int) :
    Symmetric (t::(-t)::B) := by
  intro x hx
  simp only [List.mem_cons] at hx ⊢
  rcases hx with rfl|rfl|m
  · exact .inr (.inl rfl)
  · exact .inl (by omega)
  · exact .inr (.inr (sB _ m))

theorem Start.odd_labels_frame (b : Start qs i j a) (o : OddType qs i j a)
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (px : (X qs i a).Perm (fullChain A 1)) (pq : q%2=0)
    (py : (X qs i a).Perm (h :: (Y qs j).map (·-q))) :
    21 ≤ A ∧ core ⊆ Hb qs i j a q ∧ ∀ l ∈ Hb qs i j a q, InFrame A l := by
  let K := Hb qs i j a q
  have lk : K.length=19 := by unfold K; rw [shift_H,List.length_map,b.hl]
  have nk : K.Nodup := b.ax.ndD _
  have pk : ∀ y ∈ K, y%2=0 := by
    intro y hy
    unfold K at hy
    rw [shift_H] at hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have e := hp _ ht
    have := o.1
    omega
  have pz : ∀ x ∈ X qs i a, x%2=1 := fun x hx => (b.xb _ hx).2.2.trans o.1
  have bz : ∀ x ∈ X qs i a, -37 ≤ x ∧ x ≤ 37 :=
    fun x hx => ⟨(b.xb _ hx).1,(b.xb _ hx).2.1⟩
  rcases OddSquare.complete b.ax.nd nk b.ax.size lk b.ax.sym (zero_label b o pq py)
    py (common_cover b q) with ⟨sk,c⟩|⟨x,hx,B,sB,lB,t,c,f⟩
  · obtain ⟨low,high⟩ := read_table ba px b.ax.nd b.ax.size b.ax.sym bz pz lk sk pk c
    by_cases a19 : A=19
    · subst A
      exact (small b o px (low rfl) (q:=q) (e:=0) (fun _ hm _ => hm)).elim
    have l : 21≤A := by omega
    exact ⟨l,high l⟩
  have pb (y : Int) (hy : y ∈ B) : y%2=0 := pk y (t.symm.subset
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
  have ph := pz h (py.symm.subset List.mem_cons_self)
  have ex := pz x hx
  have lift (u : Int) (e : u%2=0) : ∀ z ∈ u::(-u)::B, z%2=0 := by
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with m|m|m
    · omega
    · omega
    · exact pb _ m
  obtain ⟨low,high⟩ := read_table ba px b.ax.nd b.ax.size b.ax.sym bz pz
    (by simp [lB]) (sym_add B sB (x-h)) (lift _ (by omega)) c
  obtain ⟨_,other⟩ := read_table ba px b.ax.nd b.ax.size b.ax.sym bz pz
    (by simp [lB]) (sym_add B sB (-x-h)) (lift _ (by omega)) f
  by_cases a19 : A=19
  · subst A
    exfalso
    apply small b o px (low rfl) (q:=q) (e:= -x-h)
    intro y hy ne
    have m := t.subset hy
    simp only [List.mem_cons] at m ⊢
    rcases m with m|m|m
    · exact .inl m
    · exact False.elim (ne m)
    · exact .inr (.inr m)
  have l : 21≤A := by omega
  obtain ⟨u,v⟩ := high l
  obtain ⟨u',v'⟩ := other l
  refine ⟨l,?_,?_⟩
  · intro y hy
    apply t.symm.subset
    have m := u hy
    have m' := u' hy
    simp only [List.mem_cons] at m m' ⊢
    rcases m with e|e|e
    · exact .inl e
    · rcases m' with f|f|f
      · exact .inr (.inl f)
      · omega
      · exact .inr (.inr f)
    · exact .inr (.inr e)
  · intro y hy
    have m := t.subset hy
    simp only [List.mem_cons] at m
    rcases m with e|e|e
    · subst y; exact v _ (.head _)
    · subst y; exact v' _ (.head _)
    · exact v _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))

theorem Regular.labels (w : Regular qs i j a z r d s)
    (ba : 19 ≤ A ∧ A ≤ 37 ∧ A%2=1)
    (px : (X qs i a).Perm (fullChain A 1)) (pq : q%2=0)
    (py : (X qs i a).Perm (h :: (Y qs j).map (·-q))) :
    21 ≤ A ∧ core ⊆ Hb qs i j a q ∧ ∀ l ∈ Hb qs i j a q, InFrame A l :=
  w.1.b.odd_labels_frame w.1.o ba px pq py

end Queen75.Third
