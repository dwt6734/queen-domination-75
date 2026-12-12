import Queen75.OddGeo

/-!
# Loss from the four exceptional incidences at an extreme line

A point not paid by the inner interval must lie on a specified
exceptional diagonal. Repeated incidences are permitted in the bill.
-/
namespace Queen75.OddLP
open Queen75.Large Queen75.FourthLP
open Queen75.Double (tot tot_append tot_perm)



private theorem extras {l : List Int} (m : kernelLabels ⊆ l) (len : l.length = 19) :
    ∃ a b : Int, ∀ z ∈ l, (-16 ≤ z ∧ z ≤ 16) ∨ z=a ∨ z=b := by
  obtain ⟨u,h⟩ := Even.extraction _ _ (show kernelLabels.Nodup by decide) m
  have n := h.length_eq
  rw [List.length_append,len,show kernelLabels.length = 17 by rfl] at n
  obtain ⟨a,b,rfl⟩ : ∃ a b, u=[a,b] := by
    match u with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp only [List.length_cons,List.length_nil] at n; omega
  have band : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  refine ⟨a,b,?_⟩
  intro z hz
  rcases List.mem_append.mp (h.subset hz) with m|m
  · exact .inl (band _ m)
  · right; simpa using m

private theorem overlap (z y : Int) (oz : z%2=0) (oy : y%2=0)
    (lower : z.natAbs+10 ≤ y.natAbs) (upper : y.natAbs ≤ z.natAbs+16) :
    let a : Int := z.natAbs
    y ∈ [a+10,a+12,a+14,a+16,-(a+10),-(a+12),-(a+14),-(a+16)] := by
  simp
  omega

private theorem spread24 {xs ys ds ss : List Int} (cov : ZI.Cover xs ys ds ss)
    (ny : ys.Nodup) (ly : 18 ≤ ys.length) (py : ∀ y ∈ ys, y%2=0)
    (px : ∀ x ∈ xs, x%2=0) (ld : ds.length = 19) (ls : ss.length = 19)
    (kd : kernelLabels ⊆ ds) (ks : kernelLabels ⊆ ss) :
    ∀ x ∈ xs, ∀ z ∈ xs, x.natAbs ≤ z.natAbs+24 := by
  obtain ⟨a,b,d⟩ := extras kd ld
  obtain ⟨c,e,s⟩ := extras ks ls
  let out := fun x : Int => [a+x,b+x,c-x,e-x]
  have narrow (x : Int) (hx : x ∈ xs) (y : Int) (hy : y ∈ ys) (miss : y ∉ out x) :
      x.natAbs ≤ y.natAbs+16 ∧ y.natAbs ≤ x.natAbs+16 := by
    simp [out] at miss
    rcases cov x hx y hy with h|h
    · have := d _ h
      omega
    · have := s _ h
      omega
  intro x hx z hz
  apply Classical.byContradiction
  intro bad
  have ox := px _ hx
  have oz := px _ hz
  have gap : z.natAbs+26 ≤ x.natAbs := by omega
  let u : Int := z.natAbs
  let common := [u+10,u+12,u+14,u+16,-(u+10),-(u+12),-(u+14),-(u+16)]
  have sub : ys ⊆ out x ++ out z ++ common := by
    intro y hy
    rw [List.mem_append,List.mem_append]
    by_cases m : y ∈ out x
    · exact .inl (.inl m)
    by_cases n : y ∈ out z
    · exact .inl (.inr n)
    have lo := narrow _ hx _ hy m
    have hi := narrow _ hz _ hy n
    exact .inr (overlap z y oz (py _ hy) (by omega) hi.2)
  have h := size_subset ny sub
  rw [show (out x ++ out z ++ common).length = 16 by rfl] at h
  omega

def trim (f : Nat → Int) (x : Int) (t : Nat) := if x.natAbs ≤ t+24 then f t else 0

def penalty (f : Nat → Int) (a z : Int) :=
  if z.natAbs + 16 < a.natAbs then f z.natAbs else 0

def evens (m : Nat) : List Int :=
  0 :: Radii.signs ((List.range (m/2)).map fun i => 2*(i+1))

def inner (x y : Int) := (evens x.natAbs).filter fun t =>
  decide (y.natAbs ≤ t.natAbs + 16)

private theorem pay_full (f : Nat → Int) (hf : ∀ x, 0 ≤ f x)
    {xs us : List Int} (nd : xs.Nodup) (sub : xs ⊆ us) : tot f xs ≤ tot f us := by
  obtain ⟨r,p⟩ := Even.extraction _ _ nd sub
  have h (l : List Int) : 0 ≤ tot f l := by
    induction l with
    | nil => exact Int.le_refl _
    | cons x xs ih => exact Int.add_nonneg (hf _) ih
  rw [tot_perm _ p,tot_append]
  have := h r
  omega

private theorem account (ft : Nat → Int) (u y a b c d : Int) :
    tot ft ([a,b,c,d].filter (fun z => decide (z.natAbs+16 < y.natAbs ∧ u.natAbs ≤ z.natAbs+24))) =
      penalty (trim ft u) y a + penalty (trim ft u) y b + penalty (trim ft u) y c + penalty (trim ft u) y d := by
  have step (x : Int) (l : List Int) :
      tot ft ((x::l).filter (fun z => decide (z.natAbs+16 < y.natAbs ∧ u.natAbs ≤ z.natAbs+24))) =
        penalty (trim ft u) y x + tot ft (l.filter (fun z => decide (z.natAbs+16 < y.natAbs ∧ u.natAbs ≤ z.natAbs+24))) := by
    simp only [List.filter_cons,decide_eq_true_eq,penalty]
    by_cases h : x.natAbs+16 < y.natAbs <;> by_cases e : u.natAbs ≤ x.natAbs+24 <;> simp [tot,trim,h,e]
  rw [step,step,step,step]
  change _ + (_ + (_ + (_ + (0:Int)))) = _
  omega

private theorem bound {A : Nat} {ts : List Int} {x : Int}
    (rt : Range A ts) (tx : Top ts x) (y : Int) (ft : Nat → Int) (ht : ∀ z, 0 ≤ ft z)
    (a b c d : Int)
    (width : ∀ z ∈ ts, x.natAbs ≤ z.natAbs+24)
    (admissible : ∀ t ∈ ts, y.natAbs ≤ t.natAbs+16 ∨ t ∈ [a,b,c,d]) :
    tot ft ts ≤ tot ft (inner x y) + penalty (trim ft x) y a + penalty (trim ft x) y b +
      penalty (trim ft x) y c + penalty (trim ft x) y d := by
  let u := x
  let extras := [a,b,c,d].filter (fun z => decide (z.natAbs+16 < y.natAbs ∧ u.natAbs ≤ z.natAbs+24))
  have sub : ts ⊆ inner x y ++ extras := by
    intro t mem
    rw [List.mem_append]
    by_cases u : y.natAbs ≤ t.natAbs+16
    · have := (rt.bound _ mem).1
      have := tx.bound _ mem
      left
      refine List.mem_filter.mpr ⟨?_,decide_eq_true u⟩
      rw [evens,List.mem_cons]
      by_cases z : t=0
      · exact .inl z
      · right
        exact Nineteen.signs_abs.mpr (List.mem_map.mpr
          ⟨t.natAbs/2-1,List.mem_range.mpr (by omega),by omega⟩)
    · exact .inr (List.mem_filter.mpr
        ⟨(admissible _ mem).resolve_left u,decide_eq_true ⟨by omega,width t mem⟩⟩)
  have h := pay_full ft ht rt.nd sub
  unfold extras at h
  rw [tot_append,account] at h
  unfold u at h
  omega

theorem penalty_bound {a : Nat} {ts rs d s : List Int} {x y e f g h : Int}
    (rt : Range a ts) (rr : Range a rs) (tx : Top ts x) (ty : Top rs y)
    (cov : ZI.Cover ts rs d s) (pd : d.Perm (kernelLabels ++ [e,f]))
    (ps : s.Perm (kernelLabels ++ [g,h])) (ft fr : Nat → Int)
    (ht : ∀ z, 0 ≤ ft z) (hr : ∀ z, 0 ≤ fr z) :
    tot ft ts + tot fr rs ≤ tot ft (inner x y) + tot fr (inner y x) +
      penalty (trim ft x) y (y-e) + penalty (trim ft x) y (y-f) + penalty (trim ft x) y (g-y) + penalty (trim ft x) y (h-y) +
      penalty (trim fr y) x (x+e) + penalty (trim fr y) x (x+f) + penalty (trim fr y) x (g-x) + penalty (trim fr y) x (h-x) := by
  have band : ∀ z ∈ kernelLabels, -16 ≤ z ∧ z ≤ 16 := by decide +kernel
  have outside (t : Int) (ht : t ∈ ts) (r : Int) (hr : r ∈ rs) :
      (t.natAbs ≤ r.natAbs+16 ∧ r.natAbs ≤ t.natAbs+16) ∨
      r-t=e ∨ r-t=f ∨ r+t=g ∨ r+t=h := by
    rcases cov t ht r hr with d|s
    · rcases List.mem_append.mp (pd.subset d) with m|m
      · have := band _ m
        omega
      · simp at m; omega
    · rcases List.mem_append.mp (ps.subset s) with m|m
      · have := band _ m
        omega
      · simp at m; omega
  have ld : d.length = 19 := pd.length_eq.trans rfl
  have ls : s.length = 19 := ps.length_eq.trans rfl
  have kd : kernelLabels ⊆ d := fun _ z => pd.symm.subset (List.mem_append.mpr (.inl z))
  have ks : kernelLabels ⊆ s := fun _ z => ps.symm.subset (List.mem_append.mpr (.inl z))
  have px := fun z hz => (rt.bound z hz).1
  have py := fun z hz => (rr.bound z hz).1
  have wt := spread24 cov rr.nd (by have := rr.len; omega) py px ld ls kd ks _ tx.mem
  have neg : kernelLabels ⊆ d.map Neg.neg := by
    have sym : ∀ z ∈ kernelLabels, -z ∈ kernelLabels := by decide +kernel
    exact fun z hz => List.mem_map.mpr ⟨-z,kd (sym _ hz),by simp⟩
  have wr := spread24 (Large.transpose cov) rt.nd (by have := rt.len; omega) px py
    (by rw [List.length_map,ld]) ls neg ks _ ty.mem
  have bt := bound rt tx y ft ht (y-e) (y-f) (g-y) (h-y) wt (by
    intro t mt
    have := outside _ mt _ ty.mem
    simp
    omega)
  have br := bound rr ty x fr hr (x+e) (x+f) (g-x) (h-x) wr (by
    intro r mr
    have := outside _ tx.mem _ mr
    simp
    omega)
  omega

end Queen75.OddLP
