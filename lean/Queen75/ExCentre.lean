import Queen75.ExDefs
import Queen75.ExSplit

/-!
# Common centre in the exceptional 18 + 20 profile

Use the grid whose translated columns are odd. The two label classes
on each residue rectangle are then complementary. Nine or ten such
columns and ten rows suffice for a reflection after transposition.
That reflection exchanges the two classes, hence reflects the entire
label list. The only obstacle is a split into two lists of nine rows,
which would give a nonzero translation preserving a finite label set.
-/
namespace Queen75.Imbalance
open Queen75.ZI

private theorem finite_period {l : List Int} (pos : 0 < l.length) {t : Int}
    (period : ∀ x ∈ l, x+t ∈ l) : t = 0 := by
  letI : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨by intros; omega⟩
  have ne := List.length_pos_iff.mp pos
  cases h : l.min? with
  | none => exact (ne (List.min?_eq_none_iff.mp h)).elim
  | some a =>
    obtain ⟨ha,lo⟩ := (List.min?_eq_some_iff (fun x : Int => Int.le_refl x)
      (by intros; omega) (fun _ _ _ => Int.le_min) (by intros; omega)).mp h
    cases g : l.max? with
    | none => exact (ne (List.max?_eq_none_iff.mp g)).elim
    | some b =>
      obtain ⟨hb,hi⟩ := (List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
        (by intros; omega) (fun _ _ _ => Int.max_le)).mp g
      have := lo _ (period _ ha)
      have := hi _ (period _ hb)
      omega

/-- The two 10 by 9 rectangles cannot exchange their label classes.
Both column reflections would have to use the same parameter t. -/
private theorem swapped_nines {xs ys zs ds ss : List Int} {p : Int}
    (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup)
    (lx : xs.length=10) (ly : ys.length=9) (lz : zs.length=9)
    (ld : ds.length=9) (ls : ss.length=9)
    (first : Cover xs ys ds ss) (second : Cover xs zs ss ds)
    (hp : p%2=1) (px : ∀ x ∈ xs, x%4=p%4) : False := by
  obtain ⟨t,ht⟩ := reflect nx ny first (by omega) (by unfold Width; omega)
  obtain ⟨u,hu⟩ := reflect nx nz second (by omega) (by unfold Width; omega)
  have a := ht.1
  have b := hu.1
  rw [lx] at a b
  have eq : u=t := by omega
  subst u
  have zero : t+t=0 := by
    apply finite_period (l:=ds) (by omega)
    intro z hz
    rw [← Int.add_assoc]
    exact (hu.2.2 _).mp ((ht.2.2 _).mp hz)
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
  have := px x hx
  have := px _ (ht.2.1 x hx)
  omega

/-- Reflect the row set of a 9 by 10 or 10 by 10 rectangle. The
transposed difference labels are the negatives of the original ones. -/
private theorem ten_rows {xs ys ds ss : List Int} {q : Int}
    (nx : xs.Nodup) (ny : ys.Nodup)
    (lx : xs.length=9 ∨ xs.length=10) (ly : ys.length=10)
    (ld : ds.length=9) (ls : ss.length=9) (cov : Cover xs ys ds ss)
    (py : ∀ y ∈ ys, y%4=q%4) :
    ∃ b : Int, b%2=q%2 ∧ ∀ z : Int, z ∈ ds ↔ 2*b-z ∈ ss := by
  have flip : Cover ys xs (ds.map Neg.neg) ss := by
    intro y hy x hx
    rcases cov x hx y hy with h|h
    · exact .inl (List.mem_map.mpr ⟨_,h,by omega⟩)
    · exact .inr (by rwa [Int.add_comm])
  have nd : (ds.map Neg.neg).length=9 := by rw [List.length_map,ld]
  obtain ⟨t,r⟩ := reflect ny nx flip (by omega) (by unfold Width; omega)
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < ys.length by omega)
  have := py _ hy
  have := py _ (r.2.1 _ hy)
  refine ⟨t/2,by omega,?_⟩
  intro z
  rw [show 2*(t/2)-z = -z+t by omega,← r.2.2]
  constructor
  · intro hz
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  · intro hz
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp hz
    rwa [show z=w by omega]

private theorem heavy_class {l : List Int} {n : Nat} (r : Int)
    (par : ∀ x ∈ l, x%2=r%2) (big : 2*n ≤ l.length+1) :
    ∃ p : Int, p%2=r%2 ∧ n ≤ (part4 l p).length := by
  have := part4_total r par
  by_cases h : n ≤ (part4 l r).length
  · exact ⟨r,rfl,h⟩
  · exact ⟨r+2,by omega,by omega⟩

variable {qs : List Cell} {a : Int}

/-- Reflection of one rectangle acts on all eighteen labels because
the two classes differ by two modulo four. Only a subset of each
residue class on the board is needed for the argument. -/
private theorem reflect_classes (h : FirstAxis qs a)
    {xs ys : List Int} {p q : Int} {n : Nat}
    (nx : xs.Nodup) (ny : ys.Nodup) (cov : Cover xs ys (L qs a) (L qs a))
    (hp : p%2=1) (hq : q%2≠a%2) (hn : n=9 ∨ n=10)
    (lx : n ≤ (part4 xs p).length) (ly : 10 ≤ (part4 ys q).length) :
    ∃ b : Int, b%2≠a%2 ∧ ∀ z ∈ L qs a, 2*b-z ∈ L qs a := by
  let us := (part4 xs p).take n
  let vs := (part4 ys q).take 10
  have nu : us.Nodup := (part4_nd nx p).sublist (List.take_sublist _ _)
  have nv : vs.Nodup := (part4_nd ny q).sublist (List.take_sublist _ _)
  have lu : us.length=n := by simp only [us,List.length_take]; omega
  have lv : vs.length=10 := by simp only [vs,List.length_take]; omega
  have c : Cover us vs (part4 (L qs a) (q-p)) (part4 (L qs a) (q+p)) := by
    intro x hx y hy
    exact part4_cover cov p q x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)
  obtain ⟨b,bq,swap⟩ := ten_rows (q:=q) nu nv (by omega) lv
    (h.split (q-p) (by omega)) (h.split (q+p) (by omega)) c
    (fun _ hy => (part4_mem.mp (List.mem_of_mem_take hy)).2)
  refine ⟨b,by omega,?_⟩
  intro z hz
  by_cases zd : z%4 = (q-p)%4
  · exact (part4_mem.mp ((swap z).mp (part4_mem.mpr ⟨hz,zd⟩))).1
  · have := h.pl z hz
    have hs : z ∈ part4 (L qs a) (q+p) := part4_mem.mpr ⟨hz,by omega⟩
    have hd := (swap (2*b-z)).mpr (by rwa [show 2*b-(2*b-z)=z by omega])
    exact (part4_mem.mp hd).1

/-- In the odd case, ten odd columns in residue p force ten even
rows in a common residue. Otherwise the row counts would be 9+9. -/
private theorem ten_even (h : FirstAxis qs a) (odd : a%2=1)
    {p : Int} (hp : p%2=1) (lx : 10 ≤ (part4 (X qs a) p).length) :
    ∃ q : Int, q%2=0 ∧ 10 ≤ (part4 (Y0 qs) q).length := by
  by_cases heavy : 10 ≤ (part4 (Y0 qs) 0).length
  · exact ⟨0,rfl,heavy⟩
  by_cases heavy' : 10 ≤ (part4 (Y0 qs) 2).length
  · exact ⟨2,rfl,heavy'⟩
  have t : (part4 (Y0 qs) 0).length + (part4 (Y0 qs) 2).length = 18 :=
    (part4_total 0 h.py).trans h.yLen
  let xs := (part4 (X qs a) p).take 10
  have nx : xs.Nodup := (part4_nd h.nx p).sublist (List.take_sublist _ _)
  have len : xs.length=10 := by simp only [xs,List.length_take]; omega
  have first : Cover xs (part4 (Y0 qs) 0)
      (part4 (L qs a) (0-p)) (part4 (L qs a) (0+p)) := by
    intro x hx
    exact part4_cover h.xy p 0 x (List.mem_of_mem_take hx)
  have second : Cover xs (part4 (Y0 qs) 2)
      (part4 (L qs a) (0+p)) (part4 (L qs a) (0-p)) := by
    have cd := part4_cover h.xy p 2
    rw [part4_eq _ (show (2-p)%4=(0+p)%4 by omega),
        part4_eq _ (show (2+p)%4=(0-p)%4 by omega)] at cd
    intro x hx
    exact cd x (List.mem_of_mem_take hx)
  exact (swapped_nines nx (part4_nd h.ny 0) (part4_nd h.ny 2) len (by omega) (by omega)
    (h.split _ (by omega)) (h.split _ (by omega)) first second hp
    (fun _ hx => (part4_mem.mp (List.mem_of_mem_take hx)).2)).elim

private theorem label_centre (h : FirstAxis qs a) :
    ∃ b : Int, b%2≠a%2 ∧ ∀ z ∈ L qs a, 2*b-z ∈ L qs a := by
  by_cases odd : a%2=1
  · obtain ⟨p,hp,lx⟩ := heavy_class (l:=X qs a) (n:=10) 1
      (fun x hx => (h.px x hx).trans odd) (by rw [h.xLen]; decide)
    obtain ⟨q,hq,ly⟩ := ten_even h odd hp lx
    exact reflect_classes h h.nx h.ny h.xy hp (by omega) (.inr rfl) lx ly
  · obtain ⟨p,hp,lx⟩ := heavy_class (l:=C qs a) (n:=9) 1
      (fun x hx => by have := h.pc x hx; omega) (by rw [h.cLen]; decide)
    obtain ⟨q,hq,ly⟩ := heavy_class (l:=D0 qs) (n:=10) 1 h.pd
      (by have := h.dLen; omega)
    exact reflect_classes h h.nc h.nd h.cd hp (by omega) (.inl rfl) lx ly

/-- A reflected row keeps its coverage, and equality in the perimeter
bound leaves no room to adjoin another row. -/
private theorem add_row (h : FirstAxis qs a) {b : Int}
    (sym : ∀ z ∈ L qs a, 2*b-z ∈ L qs a) {y : Int}
    (hy : y ∈ Y0 qs) : 2*b-y ∈ Y0 qs := by
  by_cases m : 2*b-y ∈ Y0 qs
  · exact m
  have nd := List.nodup_cons.mpr ⟨m,h.ny⟩
  have cv : Cover (X qs a) ((2*b-y)::Y0 qs) (L qs a) (L qs a) := by
    intro x hx u hu
    rcases List.mem_cons.mp hu with rfl|mem
    · rcases h.xy _ hx _ hy with hd|hs
      · right
        rw [show 2*b-y+x = 2*b-(y-x) by omega]
        exact sym _ hd
      · left
        rw [show 2*b-y-x = 2*b-(y+x) by omega]
        exact sym _ hs
    · exact h.xy _ hx _ mem
  have bad := Spacing.two_directions h.nx nd
    (by rw [h.xLen]; decide) (by rw [List.length_cons,h.yLen]; decide) cv
  rw [h.xLen,List.length_cons,h.yLen,h.lLen] at bad
  omega

private theorem centred_sym {l : List Int} {b : Int} (sym : ∀ y ∈ l, 2*b-y ∈ l) :
    Symmetric (l.map (·-b)) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨_,sym y hy,by omega⟩

/-- Part I.6. The first axis forces a common integral row and label
centre b, of parity opposite to the column centre a. -/
theorem FirstAxis.common {qs : List Cell} {a : Int} (h : FirstAxis qs a) :
    ∃ b : Int, Common qs a b := by
  obtain ⟨b,hb,sym⟩ := label_centre h
  exact ⟨b,h,Ne.symm hb,centred_sym (fun _ hy => add_row h sym hy),centred_sym sym⟩

end Queen75.Imbalance
