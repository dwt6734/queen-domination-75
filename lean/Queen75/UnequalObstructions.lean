import Queen75.UnequalPlaced

/-!
## Board obstructions for the unequal split

Thirty-four labels in [-9,9] at half scale force at least five
matching queens to have their first coordinates in this interval.
The short profile allows at most one such occupied column.  The
multiples-of-three alternative violates the concentration bound.
-/
namespace Queen75.Unequal
open Queen75.Large Queen75.Four Queen75.Imbalance
set_option maxHeartbeats 3000000

variable {qs : List Cell} {p q e k c : Int} {r u d s : List Int} {i j : Nat} {flip : Bool}

private theorem lower_count {P : Int → Prop} {f : Int → Bool}
    (t : ∀ z, P z → f (2*z) = true) {l L : List Int}
    (incl : (l.map (fun z => 2*z)).Perm L)
    {us : List Int} (nd : us.Nodup) (su : us ⊆ l) (pu : ∀ z ∈ us, P z) :
    us.length ≤ (L.filter f).length := by
  let v := us.map (fun z => 2*z)
  have n : v.Nodup := by
    unfold v
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (by intro x y h; change 2*x ≠ 2*y; omega)
  have sub : v ⊆ L.filter f := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact List.mem_filter.mpr ⟨incl.subset (List.mem_map.mpr ⟨z,su hz,rfl⟩),t _ (pu _ hz)⟩
  simpa [v] using size_subset n sub

private theorem Placed.count {P : Int → Prop} {f : Int → Bool}
    (w : Placed qs i j p q flip r u d s)
    (h : Many P d s) (t : ∀ z, P z → f (2*z) = true) :
    34 ≤ ((diffAll qs p q).filter f).length + ((sumAll qs p q).filter f).length := by
  obtain ⟨D,S,nd,ns,sd,ss,m,a⟩ := h
  have hd : ∀ z ∈ D, P z := fun _ hz => a _ (List.mem_append_left S hz)
  have hs : ∀ z ∈ S, P z := fun _ hz => a _ (List.mem_append_right D hz)
  have ll := lower_count t w.diff nd sd hd
  have rr := lower_count t w.sum ns ss hs
  cases flip <;> simp only [Bool.false_eq_true,↓reduceIte] at ll rr <;> omega

theorem Placed.not_three (w : Placed qs i j p q flip r u d s)
    (cap : Spacing.score qs 1 p q ≤ 33) (h : Many (fun z => z%3=0) d s) : False := by
  let cs := Spacing.colour qs 1
  have d' : Spacing.D (cs.map (Spacing.move p q)) = diffAll qs p q := by
    simp only [Spacing.D,diffAll,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  have s' : Spacing.S (cs.map (Spacing.move p q)) = sumAll qs p q := by
    simp only [Spacing.S,sumAll,sub,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro c _
    omega
  change Spacing.nr 0 (Spacing.D (cs.map (Spacing.move p q))) +
    Spacing.nr 0 (Spacing.S (cs.map (Spacing.move p q))) ≤ 33 at cap
  rw [d',s'] at cap
  unfold Spacing.nr Spacing.res at cap
  have := w.count (f := fun z => z%3 == 0) h
    (by intro z hz; apply beq_iff_eq.mpr; omega)
  omega

private def narrowCount (l : List Int) := (l.filter fun z => decide (-18 ≤ z ∧ z ≤ 18)).length

private def nearColumns (xs : List Nat) (i : Nat) (p : Int) :=
  ((byParity id xs i).filter (fun t : Nat => decide (-18 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 18))).length

private theorem units (gs : List Cell) (i j : Nat) (p q : Int) :
    (cellGroup gs i j).length +
      narrowCount (sub (gs.map fun c => (c.2:Int)-c.1) (q-p)) +
      narrowCount (sub (gs.map fun c => (c.2:Int)+c.1) (q+p)) ≤
    2*gs.length + nearColumns (gs.map Prod.fst) i p := by
  induction gs with
  | nil => simp [narrowCount,nearColumns,byParity,cellGroup,sub]
  | cons c gs ih =>
    simp only [cellGroup,narrowCount,nearColumns,byParity,sub,List.map_cons,List.filter_cons,
      id_eq,Bool.and_eq_true,beq_iff_eq,List.length_cons,decide_eq_true_eq] at ih ⊢
    by_cases m : c.1%2=i
    · simp only [m,true_and,↓reduceIte,List.filter_cons,List.length_cons,decide_eq_true_eq]
      split <;> split <;> split <;> split <;>
        (try simp only [List.length_cons]) <;> omega
    · simp only [m,false_and,↓reduceIte]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem Placed.near_impossible (w : Placed qs i j p q flip r u d s)
    (sel : SelectedGrid qs i j)
    (hole : ∃ t : Int, ∀ z : Int, -9 ≤ z → z ≤ 9 → z ≠ t →
      (z < -1 ∨ 1 < z) → z ∈ r)
    (h : Many (fun z => -9 ≤ z ∧ z ≤ 9) d s) : False := by
  have bound := w.count (f := fun z => decide (-18 ≤ z ∧ z ≤ 18)) h
    (by intro z hz; apply decide_eq_true; omega)
  have sg : (Spacing.colour qs 1).Sublist qs := List.filter_sublist
  have mono : nearColumns ((Spacing.colour qs 1).map Prod.fst) i p ≤
      nearColumns (qs.map Prod.fst) i p :=
    (((sg.map Prod.fst).filter fun t => t%2 == i).filter
      fun t : Nat => decide (-18 ≤ (t:Int)-p ∧ (t:Int)-p ≤ 18)).length_le
  have used := units (Spacing.colour qs 1) i j p q
  have group := colour_group qs i j
  have ij := sel.opposite
  rw [show (i+j)%2=1 by omega] at group
  rw [group,sel.matching,(colour_sizes sel).2] at used
  change 9 + narrowCount (diffAll qs p q) + narrowCount (sumAll qs p q) ≤
    2*19 + nearColumns ((Spacing.colour qs 1).map Prod.fst) i p at used
  unfold narrowCount at used
  have low : 5 ≤ nearColumns (qs.map Prod.fst) i p := by omega
  have nd : (qs.map Prod.fst).Nodup ∨ OneRepeat (qs.map Prod.fst) j := by
    rcases sel.profile with r|r|r
    · exact .inl r.2.2.1
    · exact .inr r.2.2.1
    · exact .inl r.2.2.1
  have nn : (byParity id (qs.map Prod.fst) i).Nodup := by
    rcases nd with n|⟨r,xs,hr,_,nx,e⟩
    · exact n.sublist List.filter_sublist
    · have he := e.filter (fun t => t%2 == i)
      rw [List.filter_cons_of_neg (by simp; omega)] at he
      exact he.symm.nodup (nx.sublist List.filter_sublist)
  obtain ⟨t,hole⟩ := hole
  let t' := if flip then -(2*t) else 2*t
  have incl : (byParity id (qs.map Prod.fst) i).filter
      (fun v : Nat => decide (-18 ≤ (v:Int)-p ∧ (v:Int)-p ≤ 18)) ⊆
      [p.toNat,(p-2).toNat,(p+2).toNat,(p+t').toNat] := by
    intro v hv
    obtain ⟨m,hp⟩ := List.mem_filter.mp hv
    obtain ⟨mt,et⟩ := List.mem_filter.mp m
    simp at hp et
    have := w.pi
    by_cases mid : -2 ≤ (v:Int)-p ∧ (v:Int)-p ≤ 2
    · simp; omega
    by_cases eq : (v:Int)-p = t'
    · simp; omega
    let z : Int := if flip then (p-v)/2 else (v-p)/2
    have hz : z ∈ r := by
      apply hole <;> unfold z <;> unfold t' at eq <;> cases flip <;> simp only [Bool.false_eq_true,↓reduceIte] at eq ⊢ <;> omega
    have mem : (v:Int)-p ∈ sub (axis (Four.cols qs i)) p := by
      apply w.cols.subset
      refine List.mem_map.mpr ⟨z,hz,?_⟩
      unfold z
      split <;> omega
    rw [mem_sub,Int.sub_add_cancel] at mem
    obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
    exact ((vacant_mem.mp (List.mem_filter.mp hu).1).2 ((show v=u by omega) ▸ mt)).elim
  have upper : nearColumns (qs.map Prod.fst) i p ≤ 4 :=
    size_subset (nn.sublist List.filter_sublist) incl
  omega

theorem Placed.not_short (w : Placed qs i j p q flip r u d s) (sel : SelectedGrid qs i j)
    (h : Short r u d s) : False := by
  obtain ⟨⟨t,hole⟩,m⟩ := h
  exact w.near_impossible sel ⟨t,fun z a b n _ => (hole z a b n).1⟩ m

private theorem placeWidth {l : List Int} {ts : List Nat} {a : Int} {f : Bool}
    (pos : (l.map (fun x => if f then -(2*x) else 2*x)).Perm
        (sub (axis (Spacing.linesOf ts 1)) a))
    (sg : e = 1 ∨ e = -1) : ∀ x ∈ orient e l, ∀ y ∈ orient e l, x-y ≤ 36 := by
  have lim (z : Int) (hz : z ∈ l) :
      1 ≤ (if f then -(2*z) else 2*z) + a ∧
        (if f then -(2*z) else 2*z) + a ≤ 73 := by
    have m := pos.subset (List.mem_map_of_mem hz)
    rw [mem_sub] at m
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp m
    obtain ⟨t,v⟩ := List.mem_filter.mp hw
    have := (vacant_mem.mp t).1
    simp at v
    omega
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  have V := lim _ hv
  have W := lim _ hw
  rcases sg with rfl|rfl <;> cases f <;>
    simp only [Bool.false_eq_true,↓reduceIte,Int.one_mul,Int.neg_mul] at V W ⊢ <;> omega

private theorem wide {xs : List Int} {v : Int}
    (m : v = 10 ∨ v = -19 ∨ v = -10 ∨ v = 19)
    (p : xs.Perm ((strip 9).erase v)) (w : ∀ x ∈ xs, ∀ y ∈ xs, x-y ≤ 36) : False := by
  have h : (19 : Int) ∈ (strip 9).erase v ∧ (-18 : Int) ∈ (strip 9).erase v ∨
      (18 : Int) ∈ (strip 9).erase v ∧ (-19 : Int) ∈ (strip 9).erase v := by
    rcases m with rfl|rfl|rfl|rfl <;> decide
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;>
    have := w _ (p.symm.subset a) _ (p.symm.subset b) <;> omega

theorem Placed.k_le (w : Placed qs i j p q flip r u d s) (sel : SelectedGrid qs i j)
    (h : Pattern r u d s e k c) : k ≤ 8 := by
  have rng := h.range
  by_cases z : k = 9
  · subst k
    have m := h.endpoint
    have := sel.opposite
    rcases (show i=1 ∨ j=1 by omega) with rfl|rfl
    · exact (wide (by omega) h.x (placeWidth (ts:=qs.map Prod.fst) w.cols h.sign)).elim
    · exact (wide (by omega) h.y (placeWidth (ts:=qs.map Prod.snd) (f:=false) w.rows h.sign)).elim
  · omega

private def first17 : List Int := [-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7]

private theorem orient_inv {l : List Int} (sg : e=1 ∨ e= -1) {z : Int}
    (m : z ∈ orient e l) : e*z ∈ l := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  rcases sg with rfl|rfl <;> simpa using ht

private theorem Pattern.many (h : Pattern r u d s e k c) :
    Many (fun z => -9 ≤ z ∧ z ≤ 9) d s := by
  have subD : orient e first17 ⊆ d := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    apply orient_inv h.sign
    apply h.dif
    change v ∈ first17 ++ [2*c+9]
    exact List.mem_append_left _ hv
  have subS : orient e sstrip ⊆ s := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact orient_inv h.sign (h.sum hv)
  refine ⟨orient e first17,orient e sstrip,?_,?_,subD,subS,?_,?_⟩
  · rcases h.sign with rfl|rfl <;> decide +kernel
  · rcases h.sign with rfl|rfl <;> decide +kernel
  · simp only [orient,List.length_map]; decide
  · rcases h.sign with rfl|rfl <;> decide +kernel

theorem Placed.k_ge (w : Placed qs i j p q flip r u d s) (sel : SelectedGrid qs i j)
    (h : Pattern r u d s e k c) : 2 ≤ k := by
  have rng := h.range
  by_cases small : k < 2
  · exfalso
    apply w.near_impossible sel _ h.many
    refine ⟨e*c,?_⟩
    intro z a b n v
    have member : e*z ∈ strip k := by
      rcases h.sign with rfl|rfl <;>
        simp only [strip,List.mem_append,List.mem_cons,List.map_cons,List.map_nil,
          List.not_mem_nil,or_false,Int.neg_mul,Int.one_mul] <;> omega
    have ne : e*z ≠ c := by
      rcases h.sign with rfl|rfl <;> simp at n ⊢ <;> omega
    have m := orient_inv h.sign (h.x.symm.subset ((List.mem_erase_of_ne ne).mpr member))
    rcases h.sign with rfl|rfl <;> simpa using m
  · omega

end Queen75.Unequal
