import Queen75.UnequalForce
import Queen75.Eq19UShapes

/-!
# IV.3. Checking the shape after the forced-label computation

The two rectangle pairs are checked independently. We then test for
one of three conclusions: short labels on dense axes, concentration
modulo three, or the two strips with one endpoint removed from each.
-/
namespace Queen75.Unequal.Forcing
open Queen75.ZI

abbrev Record := Nat × Nat × Int × Int × Int

def many (P : Int → Bool) (D S : List Int) : Bool :=
  let a := D.filter P
  let b := S.filter P
  Matching.unique a && Matching.unique b && decide (34 ≤ a.length+b.length)

def tight (z : Int) := decide (-9 ≤ z ∧ z ≤ 9)
def three (z : Int) := z%3 == 0
def dense (r u : List Int) (t : Int) :=
  (List.range 19).all fun n =>
    let z := (n:Int)-9
    z == t || r.contains z && u.contains z

def sub (l m : List Int) := l.all m.contains
def perm (l m : List Int) := Matching.unique l && sub l m && l.length == m.length

def shape (p : Axes) (D S : List Int) (e k c : Int) : Bool :=
  let r := p.1 ++ p.2.2.1
  let u := p.2.1 ++ p.2.2.2
  if e == 0 then dense r u c && many tight D S
  else if e == 3 then many three D S
  else
    decide (e = 1 ∨ e = -1) && decide (0 ≤ k ∧ k ≤ 9) &&
    decide (c = k+1 ∨ c = -k-10) &&
    perm (orient e r) ((strip k).erase c) &&
    perm (orient e u) ((strip k).erase (-c)) &&
    sub (dstrip c) (orient e D) && sub sstrip (orient e S) &&
    hit p (e*8) (e*(2*c+10)) && hit p (e*8) (e*(-(2*c+10)))

def cross (p : Axes) : Axes := (p.1,p.2.2.2,p.2.2.1,p.2.1)

def record (p : Axes) (t : Record) : Bool :=
  let L := decode 9 11 (t.1%100) (t.1/100)
  let M := decode 10 8 (t.2.1%100) (t.2.1/100)
  check p 9 11 L && check (cross p) 10 8 M &&
  shape p (entries L false ++ entries M false) (entries L true ++ entries M true)
    t.2.2.1 t.2.2.2.1 t.2.2.2.2

def Result (r u d s : List Int) :=
  Short r u d s ∨ Many (fun z => z%3=0) d s ∨ ∃ e k c, Pattern r u d s e k c

variable {d s f g D S r u x y : List Int} {p : Axes} {e k c t : Int}

theorem many_ok {P : Int → Bool} {Q : Int → Prop} (q : ∀ z, P z=true → Q z)
    (d0 : D ⊆ d) (s0 : S ⊆ s) (h : many P D S = true) : Many Q d s := by
  simp only [many,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨_,_,nodup h.1.1,nodup h.1.2,
    fun _ hz => d0 (List.mem_filter.mp hz).1,fun _ hz => s0 (List.mem_filter.mp hz).1,h.2,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz|hz <;> exact q z (List.mem_filter.mp hz).2

theorem dense_ok (h : dense r u t = true) :
    ∃ t : Int, ∀ z : Int, -9 ≤ z → z ≤ 9 → z ≠ t → z ∈ r ∧ z ∈ u := by
  refine ⟨t,?_⟩
  intro z a b ne
  have ok := List.all_eq_true.mp h (z+9).toNat (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  rw [show ((z+9).toNat:Int)-9=z by omega] at ok
  exact ok.resolve_left ne

theorem sub_ok (h : sub r u = true) : r ⊆ u :=
  fun _ hz => List.contains_iff_mem.mp (List.all_eq_true.mp h _ hz)

theorem perm_ok (h : perm r u = true) : r.Perm u := by
  simp only [perm,Bool.and_eq_true,beq_iff_eq] at h
  exact Large.perm_of_subset (nodup h.1.1) (sub_ok h.1.2) h.2

theorem oriented {z : Int} (a : e = 1 ∨ e = -1) (m : e*z ∈ d) : z ∈ orient e d := by
  refine List.mem_map.mpr ⟨_,m,?_⟩
  rcases a with rfl|rfl <;> simp

theorem shape_ok (cv : Hits p d s) (d0 : D ⊆ d++f) (s0 : S ⊆ s++g)
    (ok : shape p D S e k c = true) :
    Result (p.1++p.2.2.1) (p.2.1++p.2.2.2) (d++f) (s++g) := by
  unfold shape at ok
  dsimp only at ok
  split at ok
  · rw [Bool.and_eq_true] at ok
    exact .inl ⟨dense_ok ok.1,many_ok (fun z => of_decide_eq_true) d0 s0 ok.2⟩
  split at ok
  · exact .inr (.inl (many_ok (fun z => beq_iff_eq.mp) d0 s0 ok))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sgn,range⟩,ep⟩,xp⟩,yp⟩,hd⟩,hs⟩,pos⟩,neg⟩ := ok
  refine .inr (.inr ⟨e,k,c,sgn,range,ep,perm_ok xp,perm_ok yp,?_,?_,?_⟩)
  · exact List.Subset.trans (sub_ok hd) (List.map_subset _ d0)
  · exact List.Subset.trans (sub_ok hs) (List.map_subset _ s0)
  · intro miss
    have md : e*8 ∉ d := fun h => miss (oriented sgn (List.mem_append.mpr (.inl h)))
    have plus := (hit_ok cv pos).resolve_left md
    have minus := (hit_ok cv neg).resolve_left md
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact oriented sgn (List.mem_append.mpr (.inl plus))
    · exact oriented sgn (List.mem_append.mpr (.inl minus))

private theorem catSub (a : D ⊆ d) (b : S ⊆ s) : D++S ⊆ d++s :=
  fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (fun t => a t) (fun t => b t))

theorem record_ok {cs : Record} (cv : Hits p d s) (cw : Hits (cross p) f g)
    (ld : d.length=9) (ls : s.length=11) (lf : f.length=10) (lg : g.length=8)
    (ok : record p cs = true) :
    Result (p.1++p.2.2.1) (p.2.1++p.2.2.2) (d++f) (s++g) := by
  simp only [record,Bool.and_eq_true] at ok
  have ds := sound cv ld ls ok.1.1
  have fg := sound cw lf lg ok.1.2
  exact shape_ok cv (catSub ds.1 fg.1)
    (catSub ds.2 fg.2) ok.2

def run : List Axes → List Record → Bool
  | [], [] => true
  | p::ps, t::ts => record p t && run ps ts
  | _, _ => false

def Valid (ps : List Axes) : Prop :=
  ∀ ⦃p : Axes⦄ ⦃d s f g : List Int⦄, p ∈ ps → Hits p d s → Hits (cross p) f g →
    d.length=9 → s.length=11 → f.length=10 → g.length=8 →
    Result (p.1++p.2.2.1) (p.2.1++p.2.2.2) (d++f) (s++g)

theorem validate {ps : List Axes} {ts : List Record} (h : run ps ts = true) : Valid ps := by
  intro p d s f g hp cv cw ld ls lf lg
  induction ps generalizing ts with
  | nil => contradiction
  | cons q ps ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [run,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl|hp
      · exact record_ok cv cw ld ls lf lg h.1
      · exact ih h.2 hp

theorem merge (ps : List Axes) (n : Nat) (u : Valid (ps.take n)) (v : Valid (ps.drop n)) :
    Valid ps := by
  intro p d s f g hp
  rw [←List.take_append_drop n ps] at hp
  rcases List.mem_append.mp hp with l|r
  · exact u l
  · exact v r

end Queen75.Unequal.Forcing
