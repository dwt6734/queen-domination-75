import Queen75.UnequalPlaced
namespace Queen75.Unequal
open Queen75.Large Queen75.Four
set_option maxHeartbeats 2400000
private theorem parts {l : List Int} {a b : Int} (hab : b=a+2)
    (h : ∀ z ∈ l, z%2=a%2) (p : Int) :
    (sub (pick l a) p ++ sub (pick l b) p).Perm (sub l p) := by
  have t : pick l b = l.filter (fun z => !(z%4 == a%4)) := by
    apply List.filter_congr
    intro z hz
    have := h z hz
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [t]
  unfold sub pick
  rw [← List.map_append]
  exact (List.filter_append_perm _ _).map _

private theorem lift' {l : List Int} {a p : Int} (c : congr l a) (h : (p-a)%2=0) :
    (half l p).map (fun x => 2*x) = sub l p := by
  simp only [half,sub,List.map_map]
  apply List.map_congr_left
  intro z hz
  have := c z hz
  simp only [Function.comp_apply]
  omega

private theorem liftNeg {l : List Int} {a p : Int} (c : congr (l.map Neg.neg) a)
    (h : (p-a)%2=0) :
    (half (l.map Neg.neg) p).map (fun x => -(2*x)) = sub l (-p) := by
  simp only [half,sub,List.map_map]
  apply List.map_congr_left
  intro z hz
  have := c (-z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  simp only [Function.comp_apply]
  omega


variable {qs : List Cell} {i j a b : Nat}

private theorem dif (h : (a+b)%2=1) (p q : Int) :
    (sub (D qs a b) (q-p) ++ sub (F qs a b) (q-p)).Perm (diffAll qs p q) := by
  unfold F D diffAll diffs
  apply parts (by omega)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  have hc : (w.1+w.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hw).2
  omega

private theorem plus (h : (a+b)%2=1) (p q : Int) :
    (sub (S qs a b) (q+p) ++ sub (G qs a b) (q+p)).Perm (sumAll qs p q) := by
  unfold G S sumAll sums
  apply parts (by omega)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  have hc : (w.1+w.2)%2=1 := beq_iff_eq.mp (List.mem_filter.mp hw).2
  omega

private theorem odd_filter {u v : List Int} {a b p : Int} (x : congr u a) (y : congr v b)
    (ha : (p-a)%4=0) (hb : (p-b)%4=2) :
    ((half u p ++ half v p).filter (fun z => z%2 == 1)).length=v.length := by
  have e : (half u p).filter (fun z => z%2 == 1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have := x _ ht
    simp
    omega
  have f : (half v p).filter (fun z => z%2 == 1) = half v p := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have := y _ ht
    simp
    omega
  rw [List.filter_append,e,f,List.nil_append,half,List.length_map]

def Realized (qs : List Cell) (i j : Nat) : Prop :=
  ∃ p q flip r u x y d s f g,
    Placed qs i j p q flip (r++x) (u++y) (d++f) (s++g) ∧ Centred r u x y d s f g ∧
    ((d++f).filter (fun z => z%2 == 1)).length=10 ∧
    ((s++g).filter (fun z => z%2 == 1)).length=8


theorem realized (sel : SelectedGrid qs i j) (sp : Split qs i j a b)
    (lab : Unequal qs a b) : Realized qs i j := by
  have ax := sp.ax
  have by' := sp.by'
  have ij := sel.opposite
  have ab : (a+b)%2=1 := by omega
  rcases on_board sel sp lab with w|w
  · obtain ⟨p,q,m,n,hp,hq,z⟩ := w.centres
    refine ⟨p,q,false,_,_,_,_,_,_,_,_,?_,w.centre m n hp hq z,
      (odd_filter w.cd w.cf (by omega) (by omega)).trans w.one.ld,
      (odd_filter w.cs w.cg (by omega) (by omega)).trans w.one.ls⟩
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · simp only [Bool.false_eq_true,↓reduceIte,List.map_append]
      rw [lift' w.cr hp,lift' w.cx (by omega)]
      exact (Eq19.halves _ i a ax p).symm
    · rw [List.map_append,lift' w.cu hq,lift' w.cy (by omega)]
      exact (Eq19.halves _ j b by' q).symm
    · rw [List.map_append,lift' w.cd (by omega),lift' w.cf (by omega)]
      exact dif ab p q
    · rw [List.map_append,lift' w.cs (by omega),lift' w.cg (by omega)]
      exact plus ab p q
  · obtain ⟨p,q,m,n,hp,hq,z⟩ := w.centres
    refine ⟨-p,q,true,_,_,_,_,_,_,_,_,?_,w.centre m n hp hq z,
      (odd_filter w.cd w.cf (by omega) (by omega)).trans w.one.ld,
      (odd_filter w.cs w.cg (by omega) (by omega)).trans w.one.ls⟩
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · simp only [↓reduceIte,List.map_append]
      rw [liftNeg w.cr hp,liftNeg w.cx (by omega)]
      exact (Eq19.halves _ i a ax (-p)).symm
    · rw [List.map_append,lift' w.cu hq,lift' w.cy (by omega)]
      exact (Eq19.halves _ j b by' q).symm
    · rw [List.map_append,lift' w.cd (by omega),lift' w.cf (by omega),show q-p=q+ -p by omega]
      exact plus ab (-p) q
    · rw [List.map_append,lift' w.cs (by omega),lift' w.cg (by omega),show q+p=q- -p by omega]
      exact dif ab (-p) q
end Queen75.Unequal
