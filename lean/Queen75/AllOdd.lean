import Queen75.EvenBoard

/-!
Part I.3. All odd lines occupied on both centred axes.
We work with the actual diagonal labels x-y and x+y, twice the
half-labels used in I.3. In particular energies scale by four.
-/

namespace Queen75
namespace AllOdd
open Even

def axis : List Int := (List.range 38).map fun (i : Nat) => 2*(i:Int)-37

private theorem axis_perm {l : List Int} (hl : l.length = 38)
    (h : axis ⊆ l) : l.Perm axis := by
  have hnd : axis.Nodup := by
    unfold axis List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range
  obtain ⟨r,hr⟩ := extraction _ _ hnd h
  have he := hr.length_eq
  rw [List.length_append,show axis.length = 38 by decide] at he
  have hn : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hn,List.append_nil] at hr
  exact hr

private theorem odd {x : Int} (h : x ∈ axis) : x%2 = 1 := by
  obtain ⟨i,_,he⟩ := List.mem_map.mp h
  omega

/-- The even--even squares in diagonal coordinates. -/
def Grid (d s : List Int) :=
  ∀ x y : Int, x%2 = 0 → x%4 = y%4 → x.natAbs + y.natAbs ≤ 72 →
    x ∈ d ∨ y ∈ s

private theorem grid {qs : List Point} (hf : Full qs)
    (hx : (X qs).Perm axis) (hy : (Y qs).Perm axis) : Grid (D qs) (S qs) := by
  intro x y hx2 hxy h
  obtain ⟨p,hp,ha⟩ := hf ((x+y)/2) ((y-x)/2) (by omega) (by omega)
    (by omega) (by omega)
  have h₁ : p.1%2 = 1 := odd (hx.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have h₂ : p.2%2 = 1 := odd (hy.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
  rcases ha with ha|ha|ha|ha
  · omega
  · omega
  · exact Or.inl (List.mem_map.mpr ⟨p,hp,by omega⟩)
  · exact Or.inr (List.mem_map.mpr ⟨p,hp,by omega⟩)

theorem Grid.swap {d s : List Int} (h : Grid d s) : Grid s d := by
  intro x y hx hxy hlen
  exact (h y x (by omega) hxy.symm (by omega)).symm

private theorem square_range (a : Int) (ha : -74 ≤ a ∧ a ≤ 74) :
    0 ≤ a*a ∧ a*a ≤ 5476 := by
  constructor
  · by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · have h := Int.mul_nonneg (show 0 ≤ 74-a by omega) (show 0 ≤ 74+a by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm a 74] at h
    omega

private theorem sq_lower {l m : List Int} (hs : l ⊆ m) (hn : l.Nodup) :
    sq l ≤ sq m := by
  obtain ⟨r,hr⟩ := extraction _ _ hn hs
  have h : sq m = sq (r ++ l) :=
    perm_sum ((hr.trans List.perm_append_comm).map (fun z => z*z))
  rw [h]
  clear h hr
  induction r with
  | nil => exact Int.le_refl _
  | cons a t ih =>
    have h₁ : 0 ≤ a*a := by
      by_cases ha : 0 ≤ a
      · exact Int.mul_nonneg ha ha
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [List.cons_append,show sq (a :: (t ++ l)) = a*a+sq (t ++ l) by rfl]
    omega

private theorem no_all_even {d s : List Int} (hc : Grid d s)
    (hd : d.length = 38) (hz : d.sum = 0) (he : sq d + sq s = 73112)
    (h : E 18 ⊆ d) : False := by
  have hn : (E 18).Nodup := (List.pairwise_append.mp (blocks_nodup 18 0)).1
  obtain ⟨hp,hdq⟩ := one_extra hn h (by decide) hd (by decide)
  rw [hz] at hp hdq
  have h₂ : (2:Int) ∉ d := fun hmem => (show (2:Int) ∉ 0 :: E 18 by decide) (hp.subset hmem)
  have h₃ : O 0 ⊆ s := by
    intro z hz'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz'
    have := List.mem_range.mp hi
    exact (hc 2 _ (by decide) (by omega) (by omega)).resolve_left h₂
  have h₄ := sq_lower h₃ (List.pairwise_append.mp (blocks_nodup 18 0)).2.1
  rw [show sq (O 0) = 62160 by decide] at h₄
  rw [show sq (E 18) = 67488 by decide] at hdq
  omega

private theorem force_even {d s : List Int} (hc : Grid d s) (k : Nat)
    (hk : k ≤ 17) (h : 4*(k:Int)+4 ∉ d ∨ -4*(k:Int)-4 ∉ d) :
    E (17-k) ⊆ s := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hi
  rcases h with h|h
  · exact (hc (4*(k:Int)+4) _ (by omega) (by omega) (by omega)).resolve_left h
  · exact (hc (-4*(k:Int)-4) _ (by omega) (by omega) (by omega)).resolve_left h

private theorem even_cut {d s : List Int} (hc : Grid d s) (hd : ¬ E 18 ⊆ d)
    (hs : ¬ E 18 ⊆ s) : ∃ k, k ≤ 17 ∧ E k ⊆ d ∧ E (17-k) ⊆ s := by
  have hz : 0 ∈ d := by
    by_cases h : 0 ∈ d
    · exact h
    exfalso
    apply hs
    intro z hmem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
    have := List.mem_range.mp hi
    exact (hc 0 _ (by decide) (by omega) (by omega)).resolve_left h
  have aux (n : Nat) (hn : n ≤ 18) :
      (∃ k, k ≤ 17 ∧ E k ⊆ d ∧ E (17-k) ⊆ s) ∨ E n ⊆ d := by
    induction n with
    | zero =>
      right
      intro z hmem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
      have := List.mem_range.mp hi
      rw [show 4*((i:Int)-((0:Nat):Int)) = 0 by omega]
      exact hz
    | succ n ih =>
      rcases ih (by omega) with h|sub
      · exact Or.inl h
      by_cases hp : 4*(n:Int)+4 ∈ d
      · by_cases hm : -4*(n:Int)-4 ∈ d
        · exact Or.inr (extendE sub hp hm)
        · exact Or.inl ⟨n,by omega,sub,force_even hc n (by omega) (.inr hm)⟩
      · exact Or.inl ⟨n,by omega,sub,force_even hc n (by omega) (.inl hp)⟩
  exact (aux 18 (by decide)).resolve_right hd

private theorem force_odd {d s : List Int} (hc : Grid d s) (n : Nat)
    (h : 4*(n:Int)+2 ∉ d ∨ -4*(n:Int)-2 ∉ d) :
    O n ⊆ s := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hi
  rcases h with h|h
  · exact (hc (4*(n:Int)+2) _ (by omega) (by omega) (by omega)).resolve_left h
  · exact (hc (-4*(n:Int)-2) _ (by omega) (by omega) (by omega)).resolve_left h

private theorem extend_odd {d : List Int} {n : Nat} (hn : n+1 ≤ 18)
    (sub : O (18-n) ⊆ d) (hp : 4*(n:Int)+2 ∈ d) (hm : -4*(n:Int)-2 ∈ d) :
    O (18-(n+1)) ⊆ d := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hi
  by_cases h0 : i = 0
  · rw [show 4*(i:Int)-70+4*((18-(n+1):Nat):Int) = -4*(n:Int)-2 by omega]
    exact hm
  by_cases h1 : i = 2*n+1
  · rw [show 4*(i:Int)-70+4*((18-(n+1):Nat):Int) = 4*(n:Int)+2 by omega]
    exact hp
  apply sub
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private theorem odd_cut {d s : List Int} (hc : Grid d s) :
    ∃ j, j ≤ 18 ∧ O j ⊆ d ∧ O (18-j) ⊆ s := by
  have empty (t : List Int) : O 18 ⊆ t := by
    intro z hz
    obtain ⟨i,hi,_⟩ := List.mem_map.mp hz
    have := List.mem_range.mp hi
    omega
  have aux (n : Nat) (hn : n ≤ 18) :
      (∃ j, j ≤ 18 ∧ O j ⊆ d ∧ O (18-j) ⊆ s) ∨ O (18-n) ⊆ d := by
    induction n with
    | zero => exact Or.inr (empty d)
    | succ n ih =>
      rcases ih (by omega) with h|sub
      · exact Or.inl h
      have hidx : 18-(18-n) = n := by omega
      by_cases hp : 4*(n:Int)+2 ∈ d
      · by_cases hm : -4*(n:Int)-2 ∈ d
        · exact Or.inr (extend_odd hn sub hp hm)
        · exact Or.inl ⟨18-n,by omega,sub,by rw [hidx]; exact force_odd hc n (.inr hm)⟩
      · exact Or.inl ⟨18-n,by omega,sub,by rw [hidx]; exact force_odd hc n (.inl hp)⟩
  rcases aux 18 (by decide) with h|h
  · exact h
  · exact ⟨0,by decide,h,empty s⟩

/-- The binary form giving the sum of three squares with zero linear sum. -/
private def form (a b : Int) := a*a+b*b+(a+b)*(a+b)

private theorem form_mod (a b p : Int) :
    form a b % p = form (a%p) (b%p) % p := by
  unfold form
  rw [Int.add_emod (a*a+b*b), Int.add_emod (a*a),
    Int.mul_emod a a, Int.mul_emod b b, Int.mul_emod (a+b) (a+b),
    Int.add_emod a b, Int.add_emod (a%p*(a%p)+b%p*(b%p)), Int.add_emod (a%p*(a%p)),
    Int.mul_emod (a%p+b%p) (a%p+b%p)]

private theorem square_dvd {a p : Int} (h : p ∣ a) : p*p ∣ a*a := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u*u,?_⟩
  rw [Int.mul_assoc p u (p*u),Int.mul_left_comm u p u,Int.mul_assoc p p (u*u)]

/- The local obstruction at 5 and 17. Checking residues alone suffices
    since one divisibility by p entails divisibility by p squared. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem form_dvd (a b : Int) (p : Nat) (hp : p = 5 ∨ p = 17)
    (hd : form a b % (p:Int) = 0) : form a b % ((p:Int)*p) = 0 := by
  have cert : (List.range p).all (fun i => (List.range p).all (fun j =>
      decide (form i j % (p:Int) = 0 → i = 0 ∧ j = 0))) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have hit (x : Int) : (x%(p:Int)).toNat ∈ List.range p ∧
      ((x%(p:Int)).toNat : Int) = x%(p:Int) := by
    have := Int.emod_nonneg x (show (p:Int) ≠ 0 by omega)
    have := Int.emod_lt_of_pos x (show 0 < (p:Int) by omega)
    exact ⟨List.mem_range.mpr (by omega),by omega⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert _ (hit a).1) _ (hit b).1
  have h' := of_decide_eq_true h
  rw [(hit a).2,(hit b).2,← form_mod] at h'
  obtain ⟨ha,hb⟩ := h' hd
  have ha' := (hit a).2
  have hb' := (hit b).2
  rw [ha] at ha'
  rw [hb] at hb'
  have h₁ : (p:Int) ∣ a := Int.dvd_of_emod_eq_zero ha'.symm
  have h₂ : (p:Int) ∣ b := Int.dvd_of_emod_eq_zero hb'.symm
  exact Int.emod_eq_zero_of_dvd
    (Int.dvd_add (Int.dvd_add (square_dvd h₁) (square_dvd h₂))
      (square_dvd (Int.dvd_add h₁ h₂)))

/-- Here each square is bounded separately. This retains 16040, one
    extra candidate compared to the sharp bound in the text. Like 10280
    it is divisible by 5 but not by 25. -/
private def possible (e : Int) :=
  e < 0 ∨ e > 16428 ∨ e = 3944 ∨ e = 16040 ∨ e = 10280

private instance (e : Int) : Decidable (possible e) := by
  unfold possible
  infer_instance

private theorem no_triple {a b c : Int} (ha : -74 ≤ a ∧ a ≤ 74)
    (hb : -74 ≤ b ∧ b ≤ 74) (hc : -74 ≤ c ∧ c ≤ 74)
    (hz : a+b+c = 0) (he : possible (a*a+b*b+c*c)) : False := by
  have h₁ := square_range a ha
  have h₂ := square_range b hb
  have h₃ := square_range c hc
  have h : a*a+b*b+c*c = form a b := by
    rw [show c = -(a+b) by omega,Int.neg_mul_neg]
    rfl
  have h₅ := form_dvd a b 5 (by decide)
  have h₁₇ := form_dvd a b 17 (by decide)
  rcases he with he|he|he|he|he
  · omega
  · omega
  · rw [← h,he] at h₁₇
    exact (show (3944:Int) % (17*17) ≠ 0 by decide) (h₁₇ (by decide))
  · rw [← h,he] at h₅
    exact (show (16040:Int) % (5*5) ≠ 0 by decide) (h₅ (by decide))
  · rw [← h,he] at h₅
    exact (show (10280:Int) % (5*5) ≠ 0 by decide) (h₅ (by decide))

private def residual (k : Nat) := 73112 - sq (E k ++ O k) -
  sq (E (17-k) ++ O (18-k))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem references (k : Nat) (hk : k ≤ 17) :
    (E (17-k) ++ O (18-k)).sum = 0 ∧ possible (residual k) := by
  have h : (List.range 18).all (fun i =>
      decide ((E (17-i) ++ O (18-i)).sum = 0 ∧ possible (residual i))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

def Bound (l : List Int) := ∀ x ∈ l, -74 ≤ x ∧ x ≤ 74

private theorem surplus {l m : List Int} (hn : l.Nodup) (h : l ⊆ m)
    (hl : l.length = 35) (hm : m.length = 38) (hz : l.sum = 0) (hmz : m.sum = 0)
    (hb : Bound m) (he : possible (sq m - sq l)) : False := by
  obtain ⟨r,hr⟩ := extraction _ _ hn h
  have hlen := hr.length_eq
  rw [List.length_append] at hlen
  have hr3 : r.length = 3 := by omega
  match r with
  | [] => contradiction
  | [_] => simp at hr3
  | [_,_] => simp at hr3
  | [a,b,c] =>
    have hp : m.Perm (a :: b :: c :: l) := hr.trans List.perm_append_comm
    have h₁ := perm_sum hp
    have h₂ : sq m = a*a+(b*b+(c*c+sq l)) := perm_sum (hp.map (fun z => z*z))
    simp only [List.sum_cons] at h₁
    apply no_triple (a:=a) (b:=b) (c:=c) (hb _ (hp.symm.subset (by simp)))
      (hb _ (hp.symm.subset (by simp))) (hb _ (hp.symm.subset (by simp))) (by omega)
    rw [show a*a+b*b+c*c = sq m - sq l by omega]
    exact he
  | _::_::_::_::_ => simp only [List.length_cons] at hr3; omega

/-- Normalized orientation. The excess of one entry in the first list
    has to be zero and the other list would require an impossible triple. -/
private theorem normalized {d s : List Int} (hd : d.length = 38)
    (hs : s.length = 38) (hz : d.sum = 0) (hw : s.sum = 0) (hb : Bound s)
    (he : sq d + sq s = 73112) (k : Nat) (hk : k ≤ 17)
    (h₁ : E k ++ O k ⊆ d) (h₂ : E (17-k) ++ O (18-k) ⊆ s) : False := by
  have hl₁ : (E k ++ O k).length = 37 := by
    simp only [E,O,List.length_append,List.length_map,List.length_range]
    omega
  have hl₂ : (E (17-k) ++ O (18-k)).length = 35 := by
    simp only [E,O,List.length_append,List.length_map,List.length_range]
    omega
  have hdq := (one_extra (blocks_nodup k k) h₁ hl₁ hd (reference k (by omega)).1).2
  rw [hz] at hdq
  obtain ⟨h₃,h₄⟩ := references k hk
  apply surplus (blocks_nodup _ _) h₂ hl₂ hs h₃ hw hb
  rw [show sq s - sq (E (17-k) ++ O (18-k)) = residual k by unfold residual; omega]
  exact h₄

theorem no_lists {d s : List Int} (hd : d.length = 38) (hs : s.length = 38)
    (hz : d.sum = 0) (hw : s.sum = 0) (hb₁ : Bound d) (hb₂ : Bound s)
    (he : sq d + sq s = 73112) (hc : Grid d s) : False := by
  have he' : sq s + sq d = 73112 := by omega
  obtain ⟨k,hk,hkd,hks⟩ := even_cut hc (no_all_even hc hd hz he)
    (no_all_even hc.swap hs hw he')
  obtain ⟨j,hj,hjd,hjs⟩ := odd_cut hc
  have h₁ : E k ++ O j ⊆ d := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hkd h) (fun h => hjd h)
  have h₂ : E (17-k) ++ O (18-j) ⊆ s := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hks h) (fun h => hjs h)
  have ha := size (blocks_nodup _ _) h₁
  have hb := size (blocks_nodup _ _) h₂
  simp only [E,O,List.length_append,List.length_map,List.length_range] at ha hb
  have hjk : j = k ∨ j = k+1 := by omega
  rcases hjk with rfl|hjk
  · exact normalized hd hs hz hw hb₂ he _ hk h₁ h₂
  · apply normalized hs hd hw hz hb₁ he' (17-k) (by omega)
    · rw [show 18-j = 17-k by omega] at h₂
      exact h₂
    · rw [show 17-(17-k) = k by omega,show 18-(17-k) = j by omega]
      exact h₁

theorem no_centred {qs : List Point} (hb : InBoard qs) (hf : Full qs)
    (len : qs.length = 38) (hx : axis ⊆ X qs) (hy : axis ⊆ Y qs) : False := by
  have hX := axis_perm (by simp [X,len]) hx
  have hY := axis_perm (by simp [Y,len]) hy
  obtain ⟨h₁,h₂,h₃⟩ := energy qs
  rw [perm_sum hX,perm_sum hY,show axis.sum = 0 by decide] at h₁ h₂
  have h₄ : sq (X qs) = sq axis := perm_sum (hX.map (fun z => z*z))
  have h₅ : sq (Y qs) = sq axis := perm_sum (hY.map (fun z => z*z))
  rw [h₄,h₅,show sq axis = 18278 by decide] at h₃
  apply no_lists (by simp [D,len]) (by simp [S,len]) (by omega) (by omega) _ _
    (by omega) (grid hf hX hY)
  · intro x hx'
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hx'
    have := hb p hp
    omega
  · intro x hx'
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hx'
    have := hb p hp
    omega

end AllOdd

/-- Part I.3 in zero-based board coordinates. All 38 even-indexed axes of
    each kind being occupied amounts to all odd axes in centred coordinates. -/
theorem no_all_odd {qs : List Cell} (ok : Legal 75 qs) (dom : Dominates 75 qs)
    (len : qs.length = 38)
    (hx : ∀ x : Nat, x < 75 → x%2 = 0 → x ∈ qs.map Prod.fst)
    (hy : ∀ y : Nat, y < 75 → y%2 = 0 → y ∈ qs.map Prod.snd) : False := by
  apply AllOdd.no_centred (Even.centre_board ok) (Even.centre_full dom) (by simp [len])
  · intro x hx'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx'
    have := List.mem_range.mp hi
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (hx (2*i) (by omega) (by omega))
    exact List.mem_map.mpr ⟨Even.centre q,List.mem_map.mpr ⟨q,hq,rfl⟩,
      by simp only [Even.centre]; omega⟩
  · intro y hy'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy'
    have := List.mem_range.mp hi
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (hy (2*i) (by omega) (by omega))
    exact List.mem_map.mpr ⟨Even.centre q,List.mem_map.mpr ⟨q,hq,rfl⟩,
      by simp only [Even.centre]; omega⟩

end Queen75
