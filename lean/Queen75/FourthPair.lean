import Queen75.FourthSoloProof
import Queen75.FourthPairTable

/-!
# Pairing the two completed squares

Both squares have the same nine diagonal labels. Their axes belong
to opposite even residue classes modulo four. The first is present
in full, and the second shares a board axis with it after omission
of at most one point.
-/
namespace Queen75.Large.Paired
open Queen75.Imbalance
open Queen75.Radii (signs mem_signs)

private def combine (u v : List Nat × List Nat) : Bool :=
  u.2 == v.2 &&
    u.1.all (fun x => decide (x ≤ 37) &&
      v.1.all (fun y => decide (x%4 ≠ y%4 ∧ x+y ≤ 74)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private theorem certificate : solo.all (fun u => solo.all (fun v =>
    !(combine u v) || table.contains (u.1,v.1,u.2))) = true := by
  decide +kernel

theorem in_table {ws vs ks : List Nat} (hw : Valid ws ks) (hv : Valid vs ks)
    (bw : ∀ x ∈ ws, x ≤ 37) (pair : ∀ x ∈ ws, ∀ y ∈ vs, x%4 ≠ y%4 ∧ x+y ≤ 74) :
    (ws,vs,ks) ∈ table := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp certificate (ws,ks)
    (classified.mp hw)) (vs,ks) (classified.mp hv)
  have valid : combine (ws,ks) (vs,ks) = true := by
    simp only [combine,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq]
    exact ⟨trivial,fun x hx => ⟨bw _ hx,pair _ hx⟩⟩
  simpa only [valid,Bool.not_true,Bool.false_or,List.contains_iff_mem] using test

structure Joint (w v l : List Int) : Prop where
  nw : w.Nodup
  nv : v.Nodup
  nl : l.Nodup
  sw : Symmetric w
  sv : Symmetric v
  sl : Symmetric l
  lw : w.length = 10
  lv : v.length = 10
  ll : l.length = 9
  ww : ZI.Cover w w l l
  vv : ZI.Cover v v l l
  bw : ∀ x ∈ w, -37 ≤ x ∧ x ≤ 37
  bv : ∀ y ∈ v, -74 ≤ y ∧ y ≤ 74
  gap : ∀ x ∈ v, ∀ y ∈ v, 0 < y → y < x → x+y ≤ 74
  both : ∀ x ∈ w, ∀ y ∈ v, x+y ≤ 74
  residues : ∃ r : Int, (r = 0 ∨ r = 2) ∧
    (∀ x ∈ w, x%4 = r) ∧ (∀ y ∈ v, y%4 = 2-r)

theorem Joint.cases {w v l : List Int} (h : Joint w v l) :
    ∃ ws vs ks, (ws,vs,ks) ∈ table ∧ w.Perm (signs ws) ∧ v.Perm (signs vs) ∧
      l.Perm (0 :: signs ks) := by
  obtain ⟨r,hr,wr,vr⟩ := h.residues
  obtain ⟨ws,hw,pw,pl⟩ := reduce_square h.nw h.nl h.lw h.ll h.sw h.sl
    (by intro x hx; have := h.bw x hx; omega)
    (fun _ hx _ hy => (wr _ hx).trans (wr _ hy).symm)
    (by intro x hx; have := wr x hx; omega)
    (by intro x hx y hy _ _; have := h.bw x hx; have := h.bw y hy; omega) h.ww
  obtain ⟨vs,hv,pv,_⟩ := reduce_square h.nv h.nl h.lv h.ll h.sv h.sl h.bv
    (fun _ hx _ hy => (vr _ hx).trans (vr _ hy).symm)
    (by intro x hx; have := vr x hx; omega) h.gap h.vv
  have wx (x : Nat) (hx : x ∈ ws) : (x:Int) ∈ w :=
    pw.symm.subset (mem_signs.mpr ⟨x,hx,.inl rfl⟩)
  have vy (y : Nat) (hy : y ∈ vs) : (y:Int) ∈ v :=
    pv.symm.subset (mem_signs.mpr ⟨y,hy,.inl rfl⟩)
  refine ⟨ws,vs,_,in_table hw hv ?_ ?_,pw,pv,pl⟩
  · intro x hx
    have := h.bw _ (wx _ hx)
    omega
  · intro x hx y hy
    have := wr _ (wx _ hx)
    have := vr _ (vy _ hy)
    have := h.both _ (wx _ hx) _ (vy _ hy)
    omega

end Queen75.Large.Paired
