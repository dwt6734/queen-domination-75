import Queen75.ThirdRadius

namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.ZI
variable {qs : List Cell} {i j : Nat} {a : Int}

structure Band (qs : List Cell) (i j : Nat) (a q h A : Int) : Prop where
  b : Start qs i j a
  ev : EvenType qs i j a
  p : q%2=1
  radius : 28 ≤ A ∧ A ≤ 36 ∧ A%2=0
  px : (X qs i a).Perm (band A)
  py : (X qs i a).Perm (h :: (Y qs j).map (·-q))
  completed : Completed (X qs i a) ((Y qs j).map (·-q)) ((H qs i j a).map (·-q)) h
  short : core ⊆ (H qs i j a).map (·-q)
  frame : ∀ t ∈ (H qs i j a).map (·-q), InFrame A t

theorem Start.band (b : Start qs i j a) (ev : EvenType qs i j a) :
    ∃ q h A : Int, Band qs i j a q h A := by
  obtain ⟨q,h,p,c⟩ := b.complete ev
  obtain ⟨A,r,x,s,f⟩ := c.frame (b.concentration q)
  exact ⟨q,h,A,b,ev,p,⟨b.radius ev p r x c.lifted f,r.2⟩,x,c.lifted,c,s,f⟩

variable {q h A : Int}

theorem Band.row_bounds (d : Band qs i j a q h A) {y : Int}
    (e : y%2=0) (u : InBand A y) (ne : y≠h) :
    -37 ≤ y+q+j ∧ y+q+j ≤ 37 := by
  have k := d.py.subset (d.px.symm.subset ((mem_band d.radius.2.2 e).mpr u))
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp k).resolve_left ne)
  have := shifted_range ht
  omega

theorem Band.q_bound (d : Band qs i j a q h A) :
    A-39 ≤ q+j ∧ q+j ≤ 39-A ∧ (A-37 ≤ q+j ∨ q+j ≤ 37-A) := by
  have r := d.radius
  have l : -A ≠ h → A-37 ≤ q+j := by
    intro ne
    have := d.row_bounds (y:=-A) (by omega) (by unfold InBand; omega) ne
    omega
  have u : A ≠ h → q+j ≤ 37-A := by
    intro ne
    have := d.row_bounds (y:=A) (by omega) (by unfold InBand; omega) ne
    omega
  have l' : 2-A ≠ h → A-39 ≤ q+j := by
    intro ne
    have := d.row_bounds (y:=2-A) (by omega) (by unfold InBand; omega) ne
    omega
  have u' : A-2 ≠ h → q+j ≤ 39-A := by
    intro ne
    have := d.row_bounds (y:=A-2) (by omega) (by unfold InBand; omega) ne
    omega
  omega

theorem Band.a_bound (d : Band qs i j a q h A) : A-37 ≤ a ∧ a ≤ 37-A := by
  have r := d.radius
  have u := shifted_range (d.px.symm.subset ((mem_band (x:=A) r.2.2 (by omega)).mpr
    (by unfold InBand; omega)))
  have l := shifted_range (d.px.symm.subset ((mem_band (x:=-A) r.2.2 (by omega)).mpr
    (by unfold InBand; omega)))
  omega

end Queen75.Third
