import Queen75.LiftTest

namespace Queen75.Lift

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem compatible : complete = true := by decide +kernel

private theorem unique : (catalog.map Prod.fst).Nodup := by decide +kernel

private theorem functional {xs : List Family} (h : (xs.map Prod.fst).Nodup)
    {zs : List Nat} {l m : List Part} (x : (zs,l) ∈ xs) (y : (zs,m) ∈ xs) :
    l=m := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨bs,t⟩ := a
    obtain ⟨n,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp x with e|e
    · cases e
      rcases List.mem_cons.mp y with f|f
      · cases f; rfl
      · exact False.elim (n (List.mem_map.mpr ⟨_,f,rfl⟩))
    · rcases List.mem_cons.mp y with f|f
      · cases f
        exact False.elim (n (List.mem_map.mpr ⟨_,e,rfl⟩))
      · exact ih nd e f

private theorem locate {zs : List Nat} {h : Int} {hs : List Int} (e : (zs,h,hs) ∈ Forty.initial) :
    ∃ ps holes, (zs,ps) ∈ catalog ∧ (hs,holes) ∈ ps ∧ h ∈ holes := by
  have c := List.all_eq_true.mp compatible _ e
  obtain ⟨⟨ys,p⟩,m,u⟩ := List.any_eq_true.mp c
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
  change (ys == zs) = true at a
  have := beq_iff_eq.mp a
  subst ys
  obtain ⟨⟨ls,xs⟩,mem,a⟩ := List.any_eq_true.mp b
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
  change (ls == hs) = true at u
  have := beq_iff_eq.mp u
  subst ls
  exact ⟨p,xs,m,mem,List.contains_iff_mem.mp v⟩

theorem both_parts {zs : List Nat} {h k : Int} {hs js : List Int}
    (f : (zs,h,hs) ∈ Forty.initial) (s : (zs,k,js) ∈ Forty.initial) :
    ∃ ps a b, (zs,ps) ∈ catalog ∧ (hs,a) ∈ ps ∧ (js,b) ∈ ps ∧ h ∈ a ∧ k ∈ b := by
  obtain ⟨ls,a,ml,ma,ha⟩ := locate f
  obtain ⟨ms,b,mm,mb,kb⟩ := locate s
  have e := functional unique ml mm
  subst ms
  exact ⟨ls,a,b,ml,ma,mb,ha,kb⟩

end Queen75.Lift
