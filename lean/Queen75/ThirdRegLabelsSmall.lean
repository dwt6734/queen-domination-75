import Queen75.ThirdRegLabelsTable

/-!
# Part III. The radius nineteen obstruction

After one symmetric completion, at most one original label is missing.
All eight odd-column queens would need this label. Each of the two
direction maps is injective, so there can be at most two such queens.
-/
namespace Queen75.Third.OddSquare
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
variable {qs : List Cell} {i j : Nat} {a q : Int}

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

private theorem pigeon {xs : List Cell} (n : xs.Nodup) (l : xs.length=8)
    {P Q : Cell → Prop} (f : ∀ c ∈ xs, P c ∨ Q c)
    (u : ∀ c ∈ xs, ∀ d ∈ xs, P c → P d → c=d)
    (v : ∀ c ∈ xs, ∀ d ∈ xs, Q c → Q d → c=d) : False := by
  match xs with
  | [] | [_] | [_,_] => simp at l
  | x::y::z::xs =>
    have a : x ∈ x::y::z::xs := by simp
    have b : y ∈ x::y::z::xs := by simp
    have c : z ∈ x::y::z::xs := by simp
    have e : y≠z := by simp at n; exact n.2.1.1
    have d : x≠y := by simp at n; exact n.1.1
    have t : x≠z := by simp at n; exact n.1.2.1
    rcases f x a with i|i
    · have j := (f y b).resolve_left (fun h => d (u _ a _ b i h))
      have k := (f z c).resolve_left (fun h => t (u _ a _ c i h))
      exact e (v _ b _ c j k)
    · have j := (f y b).resolve_right (fun h => d (v _ a _ b i h))
      have k := (f z c).resolve_right (fun h => t (v _ a _ c i h))
      exact e (u _ b _ c j k)

theorem small (b : Start qs i j a) (o : OddType qs i j a)
    (px : (X qs i a).Perm (fullChain 19 1))
    {K : List Int} (k : Limited K) {e : Int}
    (sub : ∀ t ∈ Hb qs i j a q, t≠e → t ∈ K) : False := by
  let d := fun c : Cell => (c.2:Int)-(37+(j+q))-((c.1:Int)-(37+a))
  let s := fun c : Cell => (c.2:Int)-(37+(j+q))+((c.1:Int)-(37+a))
  have nd : ((groupAt qs i j).map d).Nodup := by
    simpa only [d,diff,Spacing.D,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
      using b.ax.ndD (j+q)
  have ns : ((groupAt qs i j).map s).Nodup := by
    simpa only [s,plus,Spacing.S,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
      using b.ax.ndS (j+q)
  have n : (cellGroup qs i j).Nodup := b.ok.1.sublist List.filter_sublist
  refine pigeon n o.2.2.2.2.1 (P:=fun c => d c=e) (Q:=fun c => s c=e) ?_ ?_ ?_
  · intro c hc
    obtain ⟨m,l,_,g⟩ := selected hc
    by_cases p : d c=e
    · exact .inl p
    by_cases r : s c=e
    · exact .inr r
    exfalso
    have vd : d c ∈ Hb qs i j a q := List.mem_map.mpr ⟨_,List.mem_map_of_mem g,rfl⟩
    have vs : s c ∈ Hb qs i j a q :=
      (b.ax.labels (j+q)).symm.subset (List.mem_map.mpr ⟨_,List.mem_map_of_mem g,rfl⟩)
    have par : ((c.1:Int)-(37+a))%2=1 := by have := o.1; omega
    have lim := k _ (sub _ vd p) _ (sub _ vs r) (by unfold s d; omega)
    apply absent (i:=i) (List.mem_map_of_mem (f:=Prod.fst) m) a
    apply px.symm.subset
    unfold s d at lim
    simp [fullChain,outer]
    omega
  · intro c hc t ht p r
    exact map_unique nd (selected hc).2.2.2 (selected ht).2.2.2 (p.trans r.symm)
  · intro c hc t ht p r
    exact map_unique ns (selected hc).2.2.2 (selected ht).2.2.2 (p.trans r.symm)

end Queen75.Third.OddSquare
