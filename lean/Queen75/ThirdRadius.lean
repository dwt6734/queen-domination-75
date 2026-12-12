import Queen75.ThirdShape

/-!
# Part III. The lower bound on the outer radius

An even queen with one large and one small label would lie in a vacant
column. If two large labels occur, a large column and a large row on
different queens would force a repeated difference or sum. Counting the
available lines on the remaining axis gives the radius bound.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance

variable {qs : List Cell} {i j : Nat} {a q h A : Int}

def InBand (A z : Int) : Prop :=
  (A-18 ≤ z ∧ z ≤ A) ∨ (-A ≤ z ∧ z ≤ 18-A)

theorem mem_band {x A : Int} (p : A%2=0) (e : x%2=0) :
    x ∈ band A ↔ InBand A x := by
  simp only [band,List.mem_append,List.mem_map,List.mem_range,InBand]
  constructor
  · rintro (⟨n,m,r⟩|⟨u,⟨n,m,r⟩,rfl⟩) <;> omega
  rintro (b|b)
  · exact .inl ⟨((x-A+18)/2).toNat,by omega,by omega⟩
  · exact .inr ⟨-x,⟨((-x-A+18)/2).toNat,by omega,by omega⟩,by omega⟩

private theorem axis_count {g : Cell → Nat} {P : Cell → Bool}
    {b : Int} {pool : List Int} (n : qs.length = 38) (l : (qs.filter P).length = 9)
    (small : ∀ c ∈ qs.filter P, (g c : Int)-b ∈ pool) :
    46 ≤ (vacant 75 (qs.map g)).length + pool.length := by
  have sub : List.range 75 ⊆ vacant 75 (qs.map g) ++
      (qs.filter fun c => !(P c)).map g ++ pool.map (fun z => (z+b).toNat) := by
    intro x hx
    by_cases k : x ∈ qs.map g
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp k
      by_cases hp : P c = true
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨_,small c (List.mem_filter.mpr ⟨hc,hp⟩),by omega⟩))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨c,List.mem_filter.mpr ⟨hc,by simp [hp]⟩,rfl⟩))))
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (vacant_mem.mpr ⟨List.mem_range.mp hx,k⟩))))
  have bound := size_subset List.nodup_range sub
  simp only [List.length_range,List.length_append,List.length_map] at bound
  have count := (List.filter_append_perm P qs).length_eq
  rw [List.length_append] at count
  omega

private theorem map_unique {f : Cell → Int} {cs : List Cell} (n : (cs.map f).Nodup)
    {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs) (e : f c = f d) : c=d := by
  induction cs with
  | nil => simp at hc
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons] at n
    rcases List.mem_cons.mp hc with rfl|hc'
    · rcases List.mem_cons.mp hd with rfl|hd
      · rfl
      · exact False.elim (n.1 (List.mem_map.mpr ⟨d,hd,e.symm⟩))
    · rcases List.mem_cons.mp hd with rfl|hd
      · exact False.elim (n.1 (List.mem_map.mpr ⟨c,hc',e⟩))
      · exact ih n.2 hc' hd

private theorem locate {x y : Int} (b : 20 ≤ A)
    (free : ¬ InBand A x) (d : InFrame A (y-x)) (s : InFrame A (y+x)) :
    ((-18 ≤ x ∧ x ≤ 18) ∧ (-18 ≤ y ∧ y ≤ 18)) ∨
    (y=0 ∧ (x=2*A-18 ∨ x=18-2*A)) ∨
    (x=0 ∧ (y=2*A-18 ∨ y=18-2*A)) := by
  unfold InBand at free
  unfold InFrame at d s
  rcases d with d|d|d <;> rcases s with s|s|s <;> omega

def col (a : Int) (c : Cell) : Int := (c.1:Int)-(37+a)
def row (j : Nat) (q : Int) (c : Cell) : Int := (c.2:Int)-(37+j)-q

private theorem selected {c : Cell} (m : c ∈ cellGroup qs i j) :
    c ∈ qs ∧ c.1%2=i ∧ c.2%2=j ∧ c ∈ groupAt qs i j := by
  obtain ⟨u,w⟩ := List.mem_filter.mp m
  simp only [Bool.and_eq_true,beq_iff_eq] at w
  refine ⟨u,w.1,w.2,List.mem_filter.mpr ⟨u,beq_iff_eq.mpr ?_⟩⟩
  change (c.1+c.2)%2=(i+j)%2
  omega

private theorem absent {ts : List Nat} {v i : Nat} (m : v ∈ ts) (a : Int) :
    (v:Int)-(37+a) ∉ coords (Spacing.linesOf ts i) a := by
  intro hm
  obtain ⟨t,ht,e⟩ := List.mem_map.mp hm
  unfold Spacing.shift at e
  have k : t=v := by omega
  exact (vacant_mem.mp (List.mem_filter.mp ht).1).2 (k.symm ▸ m)

private theorem axes (b : Start qs i j a) (ev : EvenType qs i j a)
    (p : q%2=1) (ba : 20 ≤ A ∧ A ≤ 36 ∧ A%2=0)
    (x : (X qs i a).Perm (band A))
    (y : (X qs i a).Perm (h :: (Y qs j).map (·-q)))
    (f : ∀ t ∈ (H qs i j a).map (·-q), InFrame A t)
    {c : Cell} (hc : c ∈ cellGroup qs i j) :
    (col a c)%2=0 ∧ (row j q c)%2=0 ∧ ¬ InBand A (col a c) ∧
      (InBand A (row j q c) → row j q c=h) ∧
    (((-18 ≤ col a c ∧ col a c ≤ 18) ∧ (-18 ≤ row j q c ∧ row j q c ≤ 18)) ∨
      (row j q c=0 ∧ (col a c=2*A-18 ∨ col a c=18-2*A)) ∨
      (col a c=0 ∧ (row j q c=2*A-18 ∨ row j q c=18-2*A))) := by
  obtain ⟨m,l,r,g⟩ := selected hc
  have px : (col a c)%2=0 := by unfold col; have := ev.1; omega
  have py : (row j q c)%2=0 := by unfold row; omega
  have free : ¬ InBand A (col a c) := by
    intro h'
    exact absent (i:=i) (List.mem_map_of_mem (f:=Prod.fst) m) a
      (x.symm.subset ((mem_band ba.2.2 px).mpr h'))
  refine ⟨px,py,free,?_,locate ba.1 free ?_ ?_⟩
  · intro k
    rcases List.mem_cons.mp (y.subset (x.symm.subset ((mem_band ba.2.2 py).mpr k))) with e|e
    · exact e
    obtain ⟨u,hu,e⟩ := List.mem_map.mp e
    have eq : u=(c.2:Int)-(37+j) := by unfold row at e; omega
    subst u
    exact False.elim (absent (i:=j) (List.mem_map_of_mem (f:=Prod.snd) m) j hu)
  · have d : (c.2:Int)-(37+j)-((c.1:Int)-(37+a)) ∈ H qs i j a :=
      List.mem_map.mpr ⟨_,List.mem_map_of_mem g,rfl⟩
    exact f _ (List.mem_map.mpr ⟨_,d,by unfold row col; omega⟩)
  · have s : (c.2:Int)-(37+j)+((c.1:Int)-(37+a)) ∈ plus (groupAt qs i j) a j :=
      List.mem_map.mpr ⟨_,List.mem_map_of_mem g,rfl⟩
    exact f _ (List.mem_map.mpr ⟨_,(b.ax.labels j).symm.subset s,by unfold row col; omega⟩)

private theorem collision (b : Start qs i j a) {c d : Cell} (mc : c ∈ cellGroup qs i j)
    (md : d ∈ cellGroup qs i j)
    (xc : col a c = 2*A-18 ∨ col a c = 18-2*A) (yc : row j q c = 0)
    (yd : row j q d = 2*A-18 ∨ row j q d = 18-2*A) (xd : col a d = 0)
    (ba : 20 ≤ A) : False := by
  have cg := (selected mc).2.2.2
  have dg := (selected md).2.2.2
  have nd := b.ax.ndD j
  have ns := b.ax.ndS j
  simp only [diff,plus,Spacing.D,Spacing.S,List.map_map,Function.comp_def,
    Spacing.move,Spacing.shift] at nd ns
  unfold col row at *
  have e : c=d := by
    by_cases h : (c.1:Int)-(37+a)=(d.2:Int)-(37+j)-q
    · exact map_unique ns cg dg (by omega)
    · exact map_unique nd cg dg (by omega)
  subst d
  omega

theorem Start.radius (b : Start qs i j a) (ev : EvenType qs i j a)
    (p : q%2=1) (ba : 20 ≤ A ∧ A ≤ 36 ∧ A%2=0)
    (x : (X qs i a).Perm (band A))
    (y : (X qs i a).Perm (h :: (Y qs j).map (·-q)))
    (f : ∀ t ∈ (H qs i j a).map (·-q), InFrame A t) : 28 ≤ A := by
  by_cases big : 28 ≤ A
  · exact big
  have n : qs.length = 38 := by
    rw [← parity_lengths squareSum qs,b.bal.1,b.bal.2.1]
  have data := @axes qs i j a q h A b ev p ba x y f
  let pool := (List.range 7).map (fun i : Nat => 2*(i:Int)-6)
  have sm {t : Int} (pt : t%2=0) (lo : -18 ≤ t) (hi : t ≤ 18)
      (free : ¬ InBand A t) : t ∈ pool := by
    unfold InBand at free
    exact List.mem_map.mpr ⟨((t+6)/2).toNat,List.mem_range.mpr (by omega),by omega⟩
  by_cases allx : ∀ c ∈ cellGroup qs i j, col a c ∈ pool
  · have bound := axis_count (g:=Prod.fst) (b:=37+a) (pool:=pool)
      (P:=fun c => (c.1%2==i) && (c.2%2==j)) n ev.2.1 allx
    have e : (vacant 75 (qs.map Prod.fst)).length = vc qs 0 + vc qs 1 :=
      (parity_lengths id _).symm
    rw [e,show pool.length=7 by simp [pool]] at bound
    have := b.total
    omega
  have ally : ∀ d ∈ cellGroup qs i j, (d.2:Int)-(37+j+q) ∈ h :: pool := by
    intro d md
    rw [show (d.2:Int)-(37+j+q)=row j q d by unfold row; omega]
    obtain ⟨_,pd,_,exc,desc⟩ := data md
    by_cases t : InBand A (row j q d)
    · exact List.mem_cons.mpr (.inl (exc t))
    apply List.mem_cons_of_mem
    rcases desc with ⟨_,lo,hi⟩|⟨z,_⟩|⟨xd,yd⟩
    · exact sm pd lo hi t
    · exact sm pd (by omega) (by omega) t
    exfalso
    apply allx
    intro c mc
    obtain ⟨pc,_,free,_,desc'⟩ := data mc
    rcases desc' with ⟨⟨lo,hi⟩,_⟩|⟨yc,xc⟩|⟨z,_⟩
    · exact sm pc lo hi free
    · exact (collision b mc md xc yc yd xd ba.1).elim
    · exact sm pc (by omega) (by omega) free
  have bound := axis_count (g:=Prod.snd) (b:=37+j+q) (pool:=h::pool)
      (P:=fun c => (c.1%2==i) && (c.2%2==j)) n ev.2.1 ally
  have e : (vacant 75 (qs.map Prod.snd)).length = vr qs 0 + vr qs 1 :=
    (parity_lengths id _).symm
  rw [e,b.total.2,show (h::pool).length=8 by simp [pool]] at bound
  omega

end Queen75.Third
