import Queen75.FinalProfiles
import Queen75.Unpaired
namespace Queen75.Four
open Queen75.Spacing Queen75.Unpaired

def piece (ls : List Nat) (a : Nat) := ls.filter fun x => x%4 == a%4
def cols (qs : List Cell) (i : Nat) := linesOf (qs.map Prod.fst) i
def rows (qs : List Cell) (j : Nat) := linesOf (qs.map Prod.snd) j
def pick (l : List Int) (r : Int) := l.filter fun u => u%4 == r%4
def diffs (gs : List Cell) (a b : Nat) :=
  pick (gs.map fun q => (q.2:Int)-q.1) ((b:Int)-a)
def sums (gs : List Cell) (a b : Nat) :=
  pick (gs.map fun q => (q.2:Int)+q.1) ((b:Int)+a)

/-! Every label retains its multiplicity. The two residues of each
parity class are represented by a and a+2, reducing modulo four. -/

theorem piece_total {ts : List Nat} {a i : Nat} (ha : a%2 = i)
    (ht : ∀ t ∈ ts, t%2 = i) :
    (piece ts a).length + (piece ts (a+2)).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := ht t List.mem_cons_self
    have h' := ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    simp only [piece,List.filter_cons,beq_iff_eq,List.length_cons] at h' ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem lines_parity (ts : List Nat) (i : Nat) : ∀ t ∈ linesOf ts i, t%2 = i :=
  fun _ ht => beq_iff_eq.mp (List.mem_filter.mp ht).2

theorem lines_nodup (ts : List Nat) (i : Nat) : (linesOf ts i).Nodup :=
  (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist

theorem order_pieces (ts : List Nat) (i : Nat) (hi : i ≤ 1) :
    ∃ a, a%2 = i ∧ a < 4 ∧
      (piece (linesOf ts i) (a+2)).length ≤ (piece (linesOf ts i) a).length := by
  by_cases h : (piece (linesOf ts i) (i+2)).length ≤ (piece (linesOf ts i) i).length
  · exact ⟨i,by omega,by omega,h⟩
  · refine ⟨i+2,by omega,by omega,?_⟩
    unfold piece at *
    rw [show (i+2+2)%4 = i%4 by omega]
    exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-- Restrict diagonal coverage to a specified residue rectangle. -/
theorem piece_cover {xs ys : List Nat} {gs : List Cell} (h : GridCovered xs ys gs)
    (a b : Nat) : Covered (piece xs a) (piece ys b) (diffs gs a b) (sums gs a b) := by
  intro x hx y hy
  obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
  obtain ⟨hy,ey⟩ := List.mem_filter.mp hy
  simp only [beq_iff_eq] at ex ey
  obtain ⟨p,hp,hit⟩ := h x hx y hy
  rcases hit with hit|hit
  · exact Or.inl (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,hp,by omega⟩,
      beq_iff_eq.mpr (by omega)⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,hp,by omega⟩,
      beq_iff_eq.mpr (by omega)⟩)

theorem colour_group (qs : List Cell) (i j : Nat) :
    cellGroup (colour qs ((i+j)%2)) i j = cellGroup qs i j := by
  simp only [colour,byParity,cellGroup,List.filter_filter]
  congr 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,squareSum]
  omega

/-- A queen matching both parities contributes zero or two labels. A
queen matching neither contributes exactly one. -/
theorem supply {gs : List Cell} (a b : Nat)
    (hc : ∀ p ∈ gs, (p.1+p.2)%2 = (a+b)%2) :
    let m := (cellGroup gs (a%2) (b%2)).length
    let n := (diffs gs a b).length + (sums gs a b).length
    gs.length ≤ n + m ∧ n ≤ gs.length + m ∧ (n+m)%2 = gs.length%2 := by
  induction gs with
  | nil => simp [diffs,sums,cellGroup,pick]
  | cons p gs ih =>
    have h := hc p List.mem_cons_self
    have h' := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    simp only [cellGroup,diffs,sums,pick,List.map_cons,List.filter_cons,Bool.and_eq_true,
      beq_iff_eq,List.length_cons] at h' ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem label_totals {gs : List Cell} (a b : Nat)
    (hc : ∀ p ∈ gs, (p.1+p.2)%2 = (a+b)%2) :
    (diffs gs a b).length + (diffs gs a (b+2)).length = gs.length ∧
    (sums gs a b).length + (sums gs a (b+2)).length = gs.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p gs ih =>
    have h := hc p List.mem_cons_self
    obtain ⟨hd,hs⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    constructor
    · simp only [diffs,pick,List.map_cons,List.filter_cons,beq_iff_eq,List.length_cons] at hd ⊢
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · simp only [sums,pick,List.map_cons,List.filter_cons,beq_iff_eq,List.length_cons] at hs ⊢
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem opposite_labels (gs : List Cell) (a b : Nat) :
    diffs gs (a+2) (b+2) = diffs gs a b ∧ sums gs (a+2) (b+2) = sums gs a b ∧
    diffs gs (a+2) b = diffs gs a (b+2) ∧ sums gs (a+2) b = sums gs a (b+2) := by
  simp only [diffs,sums,pick]
  rw [show ((↑(b+2 : Nat):Int) - ↑(a+2 : Nat))%4 = ((b:Int)-a)%4 by omega,
      show ((↑(b+2 : Nat):Int) + ↑(a+2 : Nat))%4 = ((b:Int)+a)%4 by omega,
      show ((b:Int) - ↑(a+2 : Nat))%4 = ((↑(b+2 : Nat):Int)-a)%4 by omega,
      show ((b:Int) + ↑(a+2 : Nat))%4 = ((↑(b+2 : Nat):Int)+a)%4 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- General bounds on a rectangle, retaining the two label counts. -/
structure Bounds (x y d s : Nat) : Prop where
  tight : 0 < x → 0 < y → x+y = d+s+2 → coeff d s ((x:Int)-1) = 0
  frame : 0 < x → 0 < y → x+y ≤ d+s+2
  strict : (x,y) ∈ strictPairs → x+y ≤ d+s+1
  odd : x = y → x ≤ 20 → x+y = d+s+2 → d%2 = 1 ∧ s%2 = 1

theorem bounds {xs ys : List Nat} {gs : List Cell} (nx : xs.Nodup) (ny : ys.Nodup)
    (h : GridCovered xs ys gs) (a b : Nat) :
    Bounds (piece xs a).length (piece ys b).length
      (diffs gs a b).length (sums gs a b).length := by
  have fx : (piece xs a).Nodup := nx.sublist List.filter_sublist
  have fy : (piece ys b).Nodup := ny.sublist List.filter_sublist
  have cov := piece_cover h a b
  exact ⟨fun px py => tight_coeff fx fy px py cov,fun px py => frame fx fy px py cov,
    strict_frame fx fy cov,square_odd fx fy cov⟩

structure FourBounds (x y t r d s u v : Nat) : Prop where
  direct : Bounds x y d s
  opposite : Bounds t r d s
  mixedX : Bounds t y u v
  mixedY : Bounds x r u v
  differences : d+u = 19
  sums : s+v = 19
  lower : 9 ≤ d+s
  upper : d+s ≤ 29

/-- One product of vacant parity classes, split into its four rectangles. -/
theorem four_bounds {qs : List Cell} {i j k a b : Nat}
    (ha : a%2 = i) (hb : b%2 = j) (hk : (i+j)%2 = k)
    (nc : (colour qs k).length = 19)
    (ng : (cellGroup qs i j).length ≤ 10)
    (cov : GridCovered (cols qs i) (rows qs j) (colour qs k)) :
    FourBounds
      (piece (cols qs i) a).length (piece (rows qs j) b).length
      (piece (cols qs i) (a+2)).length (piece (rows qs j) (b+2)).length
      (diffs (colour qs k) a b).length (sums (colour qs k) a b).length
      (diffs (colour qs k) a (b+2)).length (sums (colour qs k) a (b+2)).length := by
  have h : ∀ p ∈ colour qs k, (p.1+p.2)%2 = (a+b)%2 := by
    intro p hp
    have he : (p.1+p.2)%2 = k := beq_iff_eq.mp (List.mem_filter.mp hp).2
    omega
  obtain ⟨d,s⟩ := label_totals a b h
  have sup := supply a b h
  have g := colour_group qs i j
  rw [hk] at g
  rw [ha,hb,g] at sup
  obtain ⟨dd,ss,dd',ss'⟩ := opposite_labels (colour qs k) a b
  have box := bounds (lines_nodup _ _) (lines_nodup _ _) cov
  refine ⟨box a b,?_,?_,box a (b+2),d.trans nc,s.trans nc,by omega,by omega⟩
  · rw [← dd,← ss]
    exact box (a+2) (b+2)
  · rw [← dd',← ss']
    exact box (a+2) b

end Queen75.Four
