import Queen75.NineteenScan0
import Queen75.NineteenScan1

/-! Combine the independently checked blocks and transfer membership
back to the hypothetical board. -/
namespace Queen75.Nineteen
open Queen75.Radii
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem scanned : table.all scan = true := by
  have split : table =
    ((table.drop 0).take 4) ++
    ((table.drop 4).take 4) ++
    ((table.drop 8).take 4) ++
    ((table.drop 12).take 4) ++
    ((table.drop 16).take 4) ++
    ((table.drop 20).take 4) ++
    ((table.drop 24).take 4) ++
    ((table.drop 28).take 4) ++
    ((table.drop 32).take 4) ++
    ((table.drop 36).take 4) ++
    ((table.drop 40).take 4) ++
    ((table.drop 44).take 4) ++
    ((table.drop 48).take 4) ++
    ((table.drop 52).take 4) ++
    ((table.drop 56).take 4) ++
    ((table.drop 60).take 4) ++
    ((table.drop 64).take 4) ++
    ((table.drop 68).take 4) ++
    ((table.drop 72).take 4) ++
    ((table.drop 76).take 4) ++
    ((table.drop 80).take 4) ++
    ((table.drop 84).take 4) := by decide +kernel
  conv => lhs; arg 1; rw [split]
  simp only [List.all_append, scanned0, scanned1, scanned2, scanned3, scanned4, scanned5, scanned6, scanned7, scanned8, scanned9, scanned10, scanned11, scanned12, scanned13, scanned14, scanned15, scanned16, scanned17, scanned18, scanned19, scanned20, scanned21, Bool.and_true]

private theorem distinct_radii {rs : List Nat} (h : (signs rs).Nodup) : rs.Nodup := by
  obtain ⟨nd,_,_⟩ := List.pairwise_append.mp h
  exact List.Pairwise.imp (fun {_ _} ne eq => ne (congrArg Int.ofNat eq))
    (List.pairwise_map.mp nd)

variable {Z T R K H : List Int} {p : Int}

theorem Grid.cases (g : Grid Z T R K H p) :
    ∃ zs ks rs us : List Nat, (zs,ks,rs,us) ∈ terminal ∧
      Z.Perm (signs zs) ∧ K.Perm (0::signs ks) ∧ R.Perm (signs rs) ∧ T ⊆ signs us := by
  obtain ⟨zs,ks,hv,pz,pk⟩ := reduce_square g.nz g.nk g.lz g.lk g.sz g.sk g.bz
    (fun x hx y hy => (g.pz x hx).trans (g.pz y hy).symm) g.pk g.zz
  have ht := classified.mp hv
  obtain ⟨M,e,lo,hi,pm,_,he,pr,br,sub,_,lu⟩ := g.radius pk
  have hm := List.all_eq_true.mp (show scan (zs,ks) = true from
    List.all_eq_true.mp scanned (zs,ks) ht) (M-18) (List.mem_range.mpr (by omega))
  simp only [show 18+(M-18) = M by omega, Bool.or_eq_true,beq_iff_eq] at hm
  have np : zs.head?.getD 0 % 2 ≠ M%2 := by
    clear ht hm
    cases zs with
    | nil => have hw := hv.lx; simp at hw
    | cons x xs =>
      have hx := g.pz x (pz.symm.subset (mem_signs.mpr ⟨x,by simp,.inl rfl⟩))
      simp only [List.head?_cons, Option.getD_some]
      omega
  have hc := List.all_eq_true.mp (hm.resolve_left np) e he
  let rs := (C M ks).erase e
  have all : rs.all (fun r => 0 < r && r ≤ 37 && r ≤ M) = true := by
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    intro r hr
    obtain ⟨u,v,w,_⟩ := br r hr
    exact ⟨⟨u,v⟩,w⟩
  have nd : rs.Nodup := distinct_radii (pr.nodup g.nr)
  have size : ¬(U M ks rs).length < 10 := Nat.not_lt.mpr lu
  unfold inspect at hc
  simp only [← show rs = (C M ks).erase e from rfl,all,nd,size,decide_true,
    decide_false,Bool.not_true,Bool.false_or,Bool.or_false,Bool.or_eq_true,
    List.contains_iff_mem] at hc
  exact ⟨zs,ks,rs,U M ks rs,hc.resolve_left (g.reject pz pr _),pz,pk,pr,sub⟩

end Queen75.Nineteen
