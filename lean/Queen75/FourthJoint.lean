import Queen75.FourthBoard
import Queen75.FourthPair

/-!
# From each equal-count split to the common pair table

The main column class is present in full. Its other residue class is
missing one point of the second completed set. No guessed bound on
that omitted point is needed.
-/
namespace Queen75.Large
open Queen75.Imbalance Queen75.Four Queen75.ZI

variable {qs : List Cell} {i j a b : Nat} {p q : Int}

private theorem range_R {x : Int} (hx : x ∈ sub (R qs i a) p) :
    0 ≤ x+p ∧ x+p ≤ 74 := by
  obtain ⟨u,hu,e⟩ := List.mem_map.mp (mem_sub.mp hx)
  have ub := (vacant_mem.mp (List.mem_filter.mp (List.mem_filter.mp hu).1).1).1
  change (u:Int) = x+p at e
  omega

theorem joint {v l : List Int}
    (nw : (R qs i a).Nodup) (nv : v.Nodup) (nl : l.Nodup)
    (sw : Symmetric (sub (R qs i a) p)) (sv : Symmetric v) (sl : Symmetric l)
    (lw : (R qs i a).length = 10) (lv : v.length = 10) (ll : l.length = 9)
    (ww : Cover (sub (R qs i a) p) (sub (R qs i a) p) l l) (vv : Cover v v l l)
    (miss : Missing (sub (X qs i a) p) v)
    (par : (p-a)%4 = 0 ∨ (p-a)%4 = 2) : Paired.Joint (sub (R qs i a) p) v l := by
  obtain ⟨t,m⟩ := miss
  have act (z : Int) (hz : z ∈ v) (ne : z ≠ t) : z ∈ sub (X qs i a) p :=
    (List.mem_cons.mp (m.subset hz)).resolve_left ne
  have zero := symmetric_no_zero nv sv (by omega)
  have pick (z : Int) (hz : z ∈ v) :
      z ∈ sub (X qs i a) p ∨ -z ∈ sub (X qs i a) p := by
    have ne : z ≠ 0 := fun e => zero (e ▸ hz)
    by_cases h : z=t
    · exact .inr (act _ (sv _ hz) (by omega))
    · exact .inl (act _ hz h)
  have both : ∀ x ∈ sub (R qs i a) p, ∀ y ∈ v, x+y ≤ 74 := by
    intro x hx y hy
    have := range_R hx
    have := range_R (sw _ hx)
    rcases pick _ hy with ma|ma <;> have := range_R ma <;> omega
  refine ⟨sub_nd nw _,nv,nl,sw,sv,sl,by rw [sub,List.length_map,lw],lv,ll,ww,vv,
    symmetric_bound sw,?_,?_,both,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < (sub (R qs i a) p).length by
      rw [sub,List.length_map,lw]; decide)
    have := both _ hx _ hy
    have := both _ (sw _ hx) _ hy
    have := both _ hx _ (sv _ hy)
    have := both _ (sw _ hx) _ (sv _ hy)
    omega
  · intro x hx y hy pos lt
    by_cases c : x=t ∨ -y=t
    · have := range_R (act _ (sv _ hx) (by omega))
      have := range_R (act _ hy (by omega))
      omega
    · have := range_R (act _ hx (by omega))
      have := range_R (act _ (sv _ hy) (by omega))
      omega
  · refine ⟨(p-a)%4,par,?_,?_⟩
    · intro x hx
      have := residue (mem_sub.mp hx)
      omega
    · intro y hy
      rcases pick _ hy with m|m <;> have := residue (mem_sub.mp m) <;> omega

theorem Ten.joint (h : Ten qs i j a b p q) :
    Paired.Joint (sub (R qs i a) p) (sub (U qs j b) q) (sub (F qs a b) (q-p)) := by
  have t := h.data
  have m := h.complete
  exact Large.joint t.xNodup (sub_nd t.yNodup _) (sub_nd t.dNodup _)
    t.xSymm t.ySymm t.symmetric t.xSize (by rw [sub,List.length_map,t.ySize])
    (by rw [sub,List.length_map,t.dSize]) m.left m.right m.xMiss
    (h.parity.imp And.left And.left)

theorem Nine.joint (sel : SelectedGrid qs i j) (sp : Split qs i j a b) (h : Nine qs i j a b p q) :
    ∃ v : List Int, Paired.Joint (sub (R qs i a) p) v (sub (D qs a b) (q-p)) ∧
      Missing (sub (X qs i a) p) v ∧ Missing (sub (Y qs j b) q) v := by
  have t := h.data
  obtain ⟨_,_,v,nv,sv,lv,mx,my,vv⟩ := h.noncentral sel sp
  exact ⟨v,Large.joint t.xNodup nv (sub_nd t.dNodup _)
    t.xSymm sv t.symmetric t.xSize lv (by rw [sub,List.length_map,t.dSize])
    h.complete.major vv mx (h.parity.imp And.left And.left),mx,my⟩

end Queen75.Large
