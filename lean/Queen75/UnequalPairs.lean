import Queen75.UnequalPairsTable

/-!
A centred ten-element list, all of one parity and of diameter at most 36,
is recovered from the nine positive differences from its minimum.  The
kernel check considers those nine differences.  The zero cubic sum reduces
the possibilities to 286 lists.  Looking up by the common second moment
then gives 752 pairs, retaining their order.
-/

namespace Queen75.Unequal
open Queen75.Even Queen75.ZI
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem bucket_count : (buckets.flatMap Prod.snd).length = 286 := by decide +kernel

theorem ordered_pair_count : pairs.length = 752 := by decide +kernel

private theorem least {r : List Int} (nz : 0 < r.length) :
    ∃ a ∈ r, ∀ b ∈ r, a ≤ b := by
  induction r with
  | nil => simp at nz
  | cons x xs ih =>
    by_cases z : 0 < xs.length
    · obtain ⟨a,ha,h⟩ := ih z
      by_cases le : x ≤ a
      · refine ⟨x,.head _,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · exact Int.le_trans le (h b hb)
      · refine ⟨a,.tail _ ha,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · exact h b hb
    · have n : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      exact ⟨x,.head _,by simp⟩

private theorem admitOffset (x : Int) (pos : 0 < x) (mx : x ≤ 36) (par : x%2=0) :
    x ∈ offsets := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem shiftSum (a : Int) (xs : List Int) :
    (xs.map (fun x => x - a)).sum = xs.sum - (xs.length : Int) * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,
        Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

private theorem normalize {r : List Int} (nr : r.Nodup) (lr : r.length=10)
    (sr : r.sum=0) (pr : ∀ x ∈ r, ∀ y ∈ r, x%2=y%2 ∧ x-y≤36) :
    ∃ us : List Int, us.Sublist offsets ∧ us.length = 9 ∧ us.sum%10 = 0 ∧
      r.Perm (restore us) := by
  obtain ⟨a,ha,h⟩ := least (r := r) (by omega)
  have p := List.perm_cons_erase ha
  have no := List.nodup_cons.mp (p.nodup_iff.mp nr)
  let xs := (r.erase a).map (fun x => x-a)
  have nd : xs.Nodup := by
    unfold xs
    rw [List.Nodup,List.pairwise_map]
    exact no.2.imp (by intro x y h; change x ≠ y at h; change x-a ≠ y-a; omega)
  have sub : xs ⊆ offsets := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have ne : b ≠ a := by intro e; subst b; exact no.1 hb
    have bmem := List.mem_of_mem_erase hb
    have := h b bmem
    have := pr b bmem a ha
    exact admitOffset _ (by omega) (by omega) (by omega)
  let us := offsets.filter xs.contains
  have incl : us.Sublist offsets := List.filter_sublist
  have n : us.Nodup := (show offsets.Nodup by decide).sublist incl
  have i : us ⊆ xs := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have j : xs ⊆ us := fun _ h => List.mem_filter.mpr ⟨sub h,List.contains_iff_mem.mpr h⟩
  have pm := Large.perm_of_subset nd j (by
    have := size_subset nd j
    have := size_subset n i
    omega)
  have lg := p.length_eq
  rw [List.length_cons, lr] at lg
  have E := perm_sum p
  rw [sr,List.sum_cons] at E
  have m : us.sum = -10*a := by
    rw [← perm_sum pm]
    unfold xs
    rw [shiftSum, show (r.erase a).length = 9 by omega]
    omega
  refine ⟨us,incl,?_,by omega,?_⟩
  · rw [← pm.length_eq]
    unfold xs
    rw [List.length_map]
    omega
  · have pp := (List.Perm.cons (0 : Int) pm).map (fun z => z - us.sum/10)
    change (List.map _ (0::xs)).Perm (restore us) at pp
    suffices eq : (0::xs).map (fun z => z - us.sum/10) = a::r.erase a by
      rw [eq] at pp
      exact p.trans pp
    unfold xs
    rw [List.map_cons,List.map_map,show us.sum / 10 = -a by omega,
        show (fun z => z- -a) ∘ (fun x => x-a) = id from
          funext (by intro x; simp only [Function.comp_apply,id]; omega),List.map_id]
    simp

private theorem walk_sound {xs ys : List Int} (sub : xs.Sublist ys) (acc : List Int)
    (ok : walk ys xs.length acc = true) : testOffsets (xs.reverse ++ acc) = true := by
  induction sub generalizing acc with
  | slnil => exact ok
  | @cons u v x h ih =>
    cases u with
    | nil => simpa [walk] using ok
    | cons a u =>
      have sz := h.length_le
      simp only [List.length_cons] at sz ok
      rw [walk,if_neg (by omega)] at ok
      exact ih acc (Bool.and_eq_true_iff.mp ok).2
  | @cons₂ u v x h ih =>
    have sz := h.length_le
    rw [List.length_cons,walk,if_neg (by omega)] at ok
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (x::acc) (Bool.and_eq_true_iff.mp ok).1

private theorem model (test : walk offsets.reverse 9 [] = true) {r : List Int}
    (nr : r.Nodup) (lr : r.length=10) (sr : r.sum=0)
    (pr : ∀ x ∈ r, ∀ y ∈ r, x%2=y%2 ∧ x-y≤36) (ar : cube r=0) :
    ∃ x ∈ atSquare (sq r), r.Perm x := by
  obtain ⟨us,h,l,m,p⟩ := normalize nr lr sr pr
  have ok := walk_sound h.reverse [] (by rw [List.length_reverse,l]; exact test)
  have e2 : sq r = sq (restore us) := perm_sum (p.map _)
  have e3 : cube r = cube (restore us) := perm_sum (p.map _)
  simp only [List.reverse_reverse,List.append_nil,testOffsets,m,← e3,ar,← e2,
    bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at ok
  exact ⟨restore us,ok,p⟩

private theorem pair_of_mem {x y : List Int} {q : Int}
    (hx : x ∈ atSquare q) (hy : y ∈ atSquare q) : (x,y) ∈ pairs := by
  unfold atSquare at hx hy
  cases e : buckets.lookup q with
  | none => simp [e] at hx
  | some xs =>
    simp only [e,Option.getD] at hx hy
    obtain ⟨l,t,h,_⟩ := List.lookup_eq_some_iff.mp e
    have mem : (q,xs) ∈ buckets := by rw [h]; simp
    exact List.mem_flatMap.mpr ⟨(q,xs),mem,List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩

theorem pairs_complete
    {r u : List Int} (nr : r.Nodup) (nu : u.Nodup)
    (lr : r.length=10) (lu : u.length=10) (sr : r.sum=0) (su : u.sum=0)
    (pr : ∀ x ∈ r, ∀ y ∈ r, x%2=y%2 ∧ x-y≤36)
    (pu : ∀ x ∈ u, ∀ y ∈ u, x%2=y%2 ∧ x-y≤36)
    (ar : cube r = 0) (au : cube u=0) (sq : Even.sq r = Even.sq u) :
    ∃ x y, (x,y) ∈ pairs ∧ r.Perm x ∧ u.Perm y := by
  obtain ⟨x,hx,px⟩ := model walk_ok nr lr sr pr ar
  obtain ⟨y,hy,py⟩ := model walk_ok nu lu su pu au
  rw [sq] at hx
  exact ⟨x,y,pair_of_mem hx hy,px,py⟩

end Queen75.Unequal
