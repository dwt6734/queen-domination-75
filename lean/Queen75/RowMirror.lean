import Queen75.FullMoments
import Queen75.Square

/-!
# The shared row reflection for a 20 + 18 split

The two 20 by 20 squares share their twenty vacant rows. Their reflection
constants therefore agree. Combining their two permutations of the
diagonal labels and taking sums determines this constant on the board.
-/
namespace Queen75.Full

private theorem mirror_one {xs ys : List Nat} {gs : List Cell}
    (nx : xs.Nodup) (ny : ys.Nodup) (g : GridCovered xs ys gs)
    (lx : xs.length = 20) (ly : ys.length = 20) (lg : gs.length = 19) :
    ∃ t : Int, 20*t = 2*(axis ys).sum ∧
      ((diff gs).map (fun z => t-z)).Perm (plus gs) := by
  have c : ZI.Cover (axis xs) (axis ys) (diff gs) (plus gs) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,hd|hs⟩ := g i hi j hj
    · exact .inl (List.mem_map.mpr ⟨q,hq,by omega⟩)
    · exact .inr (List.mem_map.mpr ⟨q,hq,by omega⟩)
  obtain ⟨_,t,s⟩ := ZI.square (axis_nd nx) (axis_nd ny) c
    (by simp [diff,plus]) (.inr (by simp [diff,lg]))
    (by simp [axis,diff,lx,lg]) (by simp [axis,diff,ly,lg])
  have st := s.row.1
  rw [show (axis ys).length = 20 by simp [axis,ly]] at st
  refine ⟨t,st,?_⟩
  have nd : ((diff gs).map (fun z => t-z)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact s.ndD.imp (by intro x y ne e; apply ne; omega)
  have sub : ((diff gs).map (fun z => t-z)) ⊆ plus gs := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    rw [show t-z = -z+t by omega]
    exact (s.row.2.2 (-z)).mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  obtain ⟨r,p⟩ := Even.extraction _ _ nd sub
  have l := p.length_eq
  simp only [diff,plus,List.length_append,List.length_map] at l
  rw [show r = [] by exact List.eq_nil_of_length_eq_zero (by omega),List.append_nil] at p
  exact p.symm

private theorem colours_perm (qs : List Cell) :
    (byParity squareSum qs 0 ++ byParity squareSum qs 1).Perm qs := by
  have e : (fun q => !(squareSum q % 2 == 0)) =
      (fun q => squareSum q % 2 == 1) := by
    funext q
    rcases (show squareSum q % 2 = 0 ∨ squareSum q % 2 = 1 by omega) with h|h <;>
      simp [h]
  unfold byParity
  rw [← e]
  exact List.filter_append_perm _ _

private theorem mirror_sum (xs : List Int) (t : Int) :
    (xs.map (fun z => t-z)).sum = (xs.length:Int)*t - xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,
      Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul]
    omega

/-- When one parity contains twenty vacant rows, the two full diagonal
lists are negatives of one another, including multiplicities. -/
theorem Data.row_mirror_perm {qs : List Cell} {r : List Int} {h v : Int}
    (d : Data qs r h v) (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (j : Nat) (hj : vr qs j = 20) :
    v = 0 ∧ ((diff qs).map Neg.neg).Perm (plus qs) := by
  obtain ⟨x0,x1,_⟩ := d.parity dom bal
  let ys := byParity id (vacant 75 (qs.map Prod.snd)) j
  have piece (i k : Nat) (e : (i+j)%2=k) (lx : vc qs i = 20)
      (l : (byParity squareSum qs k).length = 19) :
      ∃ t : Int, 20*t = 2*(axis ys).sum ∧
        ((diff (byParity squareSum qs k)).map (fun z => t-z)).Perm
          (plus (byParity squareSum qs k)) := by
    have g := subgrid_colour (vacancy_grid dom) i j
    rw [e] at g
    exact mirror_one ((List.nodup_range.sublist List.filter_sublist).sublist
      List.filter_sublist) ((List.nodup_range.sublist List.filter_sublist).sublist
      List.filter_sublist) g lx hj l
  have xx (i : Nat) (hi : i ≤ 1) : vc qs i = 20 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
  obtain ⟨t,a,p⟩ := piece (j%2) 0 (by omega) (xx _ (by omega)) bal.1
  obtain ⟨u,b,q⟩ := piece (1-j%2) 1 (by omega) (xx _ (by omega)) bal.2.1
  rw [show u = t by omega] at q
  have total : ((diff qs).map (fun z => t-z)).Perm (plus qs) := by
    have first := ((colours_perm qs).symm.map (fun q => (q.2:Int) - (q.1:Int))).map
      (fun z => t-z)
    have last := (colours_perm qs).map (fun q => (q.2:Int) + (q.1:Int) - 74)
    rw [List.map_append,List.map_append] at first
    rw [List.map_append] at last
    exact (first.trans (p.append q)).trans last
  have m := Even.perm_sum total
  rw [mirror_sum,d.sd,d.ss,show (diff qs).length = 38 by simp [diff,d.length]] at m
  have bv := d.bv
  have zero : t = 0 := by omega
  refine ⟨by omega,?_⟩
  rw [show (fun z : Int => t-z) = Neg.neg by funext z; omega] at total
  exact total

theorem Data.row_mirror {qs : List Cell} {r : List Int} {h v : Int}
    (d : Data qs r h v) (dom : Dominates 75 qs) (bal : Balanced19 qs)
    (j : Nat) (hj : vr qs j = 20) :
    v = 0 ∧ ∀ z : Int, z ∈ diff qs ↔ -z ∈ plus qs := by
  obtain ⟨zero,p⟩ := d.row_mirror_perm dom bal j hj
  refine ⟨zero,fun z => ⟨fun h => p.subset (List.mem_map.mpr ⟨z,h,rfl⟩),?_⟩⟩
  intro hz
  obtain ⟨w,hw,e⟩ := List.mem_map.mp (p.symm.subset hz)
  rwa [show z = w by omega]

end Queen75.Full
