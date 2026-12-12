import Queen75.FortySplit

/-!
# Completing the short residue class

The class of nine diagonal labels is shared by two rectangles. On the
square it determines a translation q and is symmetric about q. On the
other rectangle, reflection around q adds just one row. Applying the
centred square theorem again identifies that row with a missing radius.
-/
namespace Queen75.Forty
open Queen75.Imbalance Queen75.ZI

private theorem shifted {l : List Int} {q x : Int} :
    x ∈ l.map (·-q) ↔ x+q ∈ l := by
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    rwa [Int.sub_add_cancel]
  · intro hm
    exact List.mem_map.mpr ⟨_,hm,by omega⟩

private theorem shift_nd {l : List Int} (n : l.Nodup) (q : Int) :
    (l.map (·-q)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact n.imp (by intro x y ne; omega)

private theorem first_square {xs ys ds : List Int} (nx : xs.Nodup) (ny : ys.Nodup)
    (lx : xs.length=10) (ly : ys.length=10) (ld : ds.length=9)
    (cov : Cover xs ys ds ds) :
    ∃ q : Int, xs.Perm (ys.map (·-q)) ∧ Symmetric (ds.map (·-q)) := by
  obtain ⟨h,k,s⟩ := square nx ny cov rfl (.inl ld) (by omega) (by omega)
  obtain ⟨q,eq,p⟩ := s.translate (by omega)
  refine ⟨q,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,Int.add_sub_cancel,
      show (fun x : Int => x) = id from rfl,List.map_id]
      using p.map (·-q)
  · intro t ht
    have hm : 2*(t+q)-(k-h) ∈ doubled (k-h) ds :=
      List.mem_map.mpr ⟨_,shifted.mp ht,rfl⟩
    obtain ⟨d,hd,e⟩ := List.mem_map.mp (s.symD _ hm)
    exact List.mem_map.mpr ⟨d,hd,by omega⟩

private theorem extend {xs ys ds : List Int} {q : Int}
    (cov : Cover xs ys ds ds) (sd : Symmetric (ds.map (·-q))) :
    Cover xs (mirror (ys.map (·-q))) (ds.map (·-q)) (ds.map (·-q)) := by
  intro x hx y hy
  rcases mem_mirror.mp hy with hm|hm
  · rcases cov x hx _ (shifted.mp hm) with d|s
    · exact .inl (List.mem_map.mpr ⟨_,d,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨_,s,by omega⟩)
  · rcases cov x hx _ (shifted.mp hm) with d|s
    · right
      rw [show y+x = -(-y-x) by omega]
      exact sd _ (List.mem_map.mpr ⟨_,d,by omega⟩)
    · left
      rw [show y-x = -(-y+x) by omega]
      exact sd _ (List.mem_map.mpr ⟨_,s,by omega⟩)

private theorem close_ten {xs ys ds : List Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (lx : xs.length=10)
    (ly : ys.length=9) (ld : ds.length=9) (sx : Symmetric xs) (sd : Symmetric ds)
    (cov : Cover xs (mirror ys) ds ds) : xs.Perm (mirror ys) := by
  have nm : (mirror ys).Nodup := nd_distinct _
  have nz : 0 ∉ mirror ys := by
    intro hz
    have sub : xs ⊆ ds := by
      intro x hx
      rcases cov x hx 0 hz with d|s
      · simpa using sd _ d
      · simpa using s
    have := Even.size nx sub
    omega
  have lo := Even.size ny (show ys ⊆ mirror ys from fun _ h => mem_mirror.mpr (.inl h))
  have hi := Spacing.two_directions nx nm (by omega) (by omega) cov
  have := symmetric_even nm (mirror_symm _) nz
  exact (centred_square nx nm cov (by omega) (by omega) sx (mirror_symm _) sd).1

private theorem short_section {xs ys ds : List Int} {q : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (lx : xs.length=10)
    (ly : ys.length=9) (ld : ds.length=9) (sx : Symmetric xs)
    (sd : Symmetric (ds.map (·-q))) (cov : Cover xs ys ds ds) :
    ∃ h ∈ xs, xs.Perm (h :: ys.map (·-q)) ∧ Cover xs [q+h] ds ds := by
  have c := extend cov sd
  have nm := shift_nd ny q
  have p := close_ten nx nm lx (by rw [List.length_map,ly]) (by rw [List.length_map,ld]) sx sd c
  have sub : ys.map (·-q) ⊆ xs := fun _ h => p.symm.subset (mem_mirror.mpr (.inl h))
  obtain ⟨l,pl⟩ := Even.extraction _ _ nm sub
  have el := pl.length_eq
  rw [List.length_append,List.length_map] at el
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
  have pp : xs.Perm (h :: ys.map (·-q)) := pl.trans List.perm_append_comm
  have hm := pp.symm.subset (List.mem_cons_self (a:=h))
  refine ⟨h,hm,pp,?_⟩
  intro x hx y hy
  have e := List.mem_singleton.mp hy
  rcases c x hx h (p.subset hm) with d|s
  · left
    rw [show y-x = h-x+q by omega]
    exact shifted.mp d
  · right
    rw [show y+x = h+x+q by omega]
    exact shifted.mp s

theorem Split.lift {Z R H : List Int} {z r : Int} (s : Split Z R H z r) :
    ∃ q h : Int, q%2=1 ∧ h ∈ part4 Z (z+2) ∧ h ∈ Z ∧
      Z.Perm (h :: R.map (·-q)) ∧ ((q+h)::R).Perm (Z.map (·+q)) ∧
      Symmetric ((part4 H (r-z)).map (·-q)) ∧
      Cover (part4 Z (z+2)) [q+h] (part4 H (r-z)) (part4 H (r-z)) := by
  obtain ⟨q,p,sy⟩ := first_square (part4_nd s.nz z) (part4_nd s.nr r)
    s.bigZ s.bigR s.labels s.big
  have sx : Symmetric (part4 Z (z+2)) := by
    intro x hx
    obtain ⟨mx,px⟩ := part4_mem.mp hx
    have := s.parityZ
    exact part4_mem.mpr ⟨s.sym _ mx,by omega⟩
  obtain ⟨h,hm,m,c⟩ := short_section (part4_nd s.nz _) (part4_nd s.nr _)
    s.smallZ s.smallR s.labels sx sy s.small
  have pz := part4_perm z (l:=Z) (by intro x hx; rw [s.ev _ hx,s.parityZ])
  have pr := (part4_perm r (l:=R) (by intro x hx; rw [s.pr _ hx,s.parityR])).map (·-q)
  rw [List.map_append] at pr
  have perm := ((pz.symm.trans (p.append m)).trans List.perm_middle).trans (pr.cons h)
  refine ⟨q,h,?_,hm,(part4_mem.mp hm).1,perm,?_,sy,c⟩
  · obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < R.length by rw [s.lr]; decide)
    have m : y-q ∈ Z := perm.symm.subset (List.mem_cons_of_mem _ (List.mem_map_of_mem hy))
    have := s.ev _ m
    have := s.pr y hy
    omega
  · simpa only [List.map_cons,List.map_map,Function.comp_def,Int.sub_add_cancel,
      show (fun x : Int => x) = id from rfl,List.map_id,Int.add_comm h q] using
      perm.symm.map (·+q)

end Queen75.Forty
