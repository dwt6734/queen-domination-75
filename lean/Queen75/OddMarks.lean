import Queen75.OddCheck

/-! A linear certificate for the extremal support table.
The marks are recorded in order of the larger and smaller
magnitudes. A four-step gap removes the sign of the second
extreme. -/
namespace Queen75.OddLP
open Queen75.FourthLP (Mark)

def normalizeMark (p : Mark) : Mark :=
  if p.2.1.natAbs=p.2.2.natAbs+4 then (p.1,p.2.1,(p.2.2.natAbs:Int)) else p

def needed (a : Nat) : List Mark :=
  let os := ((List.range ((75-a)/2)).map fun i => 2*(i+1)).filter (fun t => decide (18 ≤ t))
  os.flatMap fun M =>
  (os.filter fun N => decide (N ≤ M ∧ M ≤ N+4)).flatMap fun N =>
  ([a,a-18].filter fun n => decide (n=a ∨ M ≤ 73-a)).flatMap fun (n : Nat) =>
  [(M:Int),-(M:Int)].flatMap fun x =>
  (if M=N+4 then [(N:Int)] else [(N:Int),-(N:Int)]).map fun y => ((n:Int),x,y)

private theorem in_needed {a n : Nat} {x y : Int}
    (hn : n=a ∨ n=a-18) (px : x ∈ pool a) (py : y ∈ pool a)
    (xy : y.natAbs ≤ x.natAbs ∧ x.natAbs ≤ y.natAbs+4)
    (ok : n=a ∨ x.natAbs ≤ 73-a) :
    ∃ z : Int, ((n:Int),x,z) ∈ needed a ∧
      (z=y ∨ x.natAbs=y.natAbs+4 ∧ z= -y) := by
  obtain ⟨mx,lx⟩ := List.mem_filter.mp px
  obtain ⟨my,ly⟩ := List.mem_filter.mp py
  simp only [decide_eq_true_eq] at lx ly
  have ox := Nineteen.signs_abs.mp ((List.mem_cons.mp mx).resolve_left (by omega))
  have oy := Nineteen.signs_abs.mp ((List.mem_cons.mp my).resolve_left (by omega))
  unfold needed
  dsimp only
  let z : Int := if x.natAbs=y.natAbs+4 then y.natAbs else y
  refine ⟨z,?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨x.natAbs,List.mem_filter.mpr ⟨ox,decide_eq_true lx⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨y.natAbs,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨oy,decide_eq_true ly⟩,decide_eq_true xy⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨n,List.mem_filter.mpr ⟨by simpa using hn,decide_eq_true ok⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨x,by simp; omega,?_⟩
    refine List.mem_map.mpr ⟨z,?_,rfl⟩
    unfold z
    split <;> simp <;> omega
  · unfold z
    split <;> omega

theorem lookup {a n : Nat} {x y : Int} {ms : List Mark}
    (cert : ms.map normalizeMark = needed a)
    (hn : n ∈ [a,a-18]) (px : x ∈ pool a) (py : y ∈ pool a) :
    (x.natAbs < y.natAbs ∨ x.natAbs > y.natAbs+4 ∨ (n=a-18 ∧ x.natAbs > 73-a)) ∨
      ((n:Int),x,y) ∈ ms ∨
      (x.natAbs=y.natAbs+4 ∧
       ((n:Int),x,-y) ∈ ms) := by
  simp at hn
  by_cases good : x.natAbs < y.natAbs ∨ x.natAbs > y.natAbs+4 ∨ (n=a-18 ∧ x.natAbs > 73-a)
  · exact .inl good
  right
  obtain ⟨z,hz,h⟩ := in_needed hn px py (by omega) (by omega)
  rw [← cert] at hz
  obtain ⟨⟨i,u,v⟩,m,e⟩ := List.mem_map.mp hz
  unfold normalizeMark at e
  dsimp only at e
  split at e
  · simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    rcases (show v=y ∨ v= -y by omega) with rfl|e
    · exact .inl m
    · rw [e] at m
      exact .inr ⟨by omega,m⟩
  · simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    rcases h with rfl|⟨h,rfl⟩
    · exact .inl m
    · exact .inr ⟨h,m⟩

theorem marks_ok {a : Nat} {ms : List Mark}
    (cert : ms.map normalizeMark = needed a) : allMarks a ms = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro x px
  apply List.all_eq_true.mpr
  intro y py
  simpa only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.and_eq_true,beq_iff_eq,or_assoc,Bool.false_eq_true,false_and,or_false]
    using lookup cert hn px py

end Queen75.OddLP

