import Queen75.ThirdEven

/-!
# Part III. Removing spacing three from the completed square

The two possible restorations have, on average, the same number of
multiples of three as the original label list. The board concentration
bound therefore rules out the exceptional radii even if one restoration
has changed this count. The test below is on the 88 classified radii,
not on queen placements.
-/
namespace Queen75.Third
open Queen75.BoardReflection Queen75.Imbalance Queen75.Radii
open Queen75.Spacing (nr res)

variable {qs : List Cell} {i j : Nat} {a : Int}

private theorem nr_perm {u v : List Int} (p : u.Perm v) : nr 0 u = nr 0 v :=
  (p.filter (fun x => x%3 == 0)).length_eq

theorem Start.concentration (b : Start qs i j a) (q : Int) :
    nr 0 ((H qs i j a).map (·-q)) ≤ 16 := by
  let gs := groupAt qs i j
  have shiftD : (H qs i j a).map (·-q) = diff gs a (j+q) := by
    simp only [H,gs,diff,Spacing.D,List.map_map,Function.comp_def,Spacing.move,Spacing.shift]
    apply List.map_congr_left
    intro x hx
    omega
  have score : Spacing.score qs ((i+j)%2) (37+a) (37+(j+q)) ≤ 33 := by
    have t := mod_three_one_repeat b.ok b.dom b.bal b.total.1 (37+a) (37+(j+q))
    rcases (show (i+j)%2=0 ∨ (i+j)%2=1 by omega) with e|e
    · rw [e]; exact t.1
    · rw [e]; exact t.2
  change nr 0 (diff gs a (j+q)) + nr 0 (plus gs a (j+q)) ≤ 33 at score
  have n : nr 0 (diff gs a (j+q)) = nr 0 (plus gs a (j+q)) :=
    nr_perm (b.ax.labels _)
  rw [shiftD]
  omega

private def base (zs : List Nat) : Nat := zs.headD 0

def band (A : Int) : List Int :=
  let pos := (List.range 10).map (fun i : Nat => A-18+2*i)
  pos ++ pos.map Neg.neg

def core : List Int := 0 :: signs [2,4,6,8,10,12,14,16]

def InFrame (A t : Int) : Prop :=
  (-18 ≤ t ∧ t ≤ 18) ∨ t=2*A-18 ∨ t=18-2*A

private def test (zs ks : List Nat) : Bool :=
  let A := (base zs:Int)+18
  !(signs zs).all (fun z => z%2==0) ||
    (decide (20 ≤ A ∧ A ≤ 36 ∧ A%2=0) && signs zs == band A &&
     core.all (fun t => (0 :: signs ks).contains t) &&
     (0 :: signs ks).all (fun t => decide ((-18 ≤ t ∧ t ≤ 18) ∨ t=2*A-18 ∨ t=18-2*A))) ||
    decide (17 ≤ nr 0 (0 :: signs ks))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem checked : table.all (fun p => test p.1 p.2) = true := by decide +kernel

private def Shape (A : Int) (Z K : List Int) : Prop :=
  (20 ≤ A ∧ A ≤ 36 ∧ A%2=0) ∧ Z.Perm (band A) ∧
  core ⊆ K ∧ ∀ t ∈ K, InFrame A t

private theorem shape {Z K : List Int} {zs ks : List Nat}
    (p : (zs,ks) ∈ table) (z : Z.Perm (signs zs)) (ev : ∀ t ∈ Z, t%2=0)
    (k : K.Perm (0 :: signs ks)) : Shape ((base zs:Int)+18) Z K ∨ 17 ≤ nr 0 K := by
  have v : test zs ks = true := List.all_eq_true.mp checked _ p
  have e : (signs zs).all (fun t => t%2==0) = true :=
    List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (ev _ (z.symm.subset ht)))
  simp only [test,e,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at v
  rcases v with ⟨⟨⟨l,x⟩,c⟩,u⟩|m
  · left
    refine ⟨l,by rw [← x]; exact z,?_,?_⟩
    · intro t ht
      exact k.symm.subset (List.contains_iff_mem.mp (List.all_eq_true.mp c _ ht))
    · intro t ht
      unfold InFrame
      exact of_decide_eq_true (List.all_eq_true.mp u _ (k.subset ht))
  · exact .inr (by rwa [nr_perm k])

private theorem nr_pair (x : Int) (B : List Int) :
    nr 0 (x::(-x)::B) = nr 0 B + (if x%3=0 then 2 else 0) := by
  by_cases h : x%3=0
  · have h' : (-x)%3=0 := by omega
    simp [nr,res,List.filter_cons,h,h']
  · have h' : (-x)%3≠0 := by omega
    simp [nr,res,List.filter_cons,h,h']

private theorem nr_mean (x y : Int) (B : List Int) :
    nr 0 (x::(-x)::B) + nr 0 (y::(-y)::B) = 2 * nr 0 (x::y::B) := by
  rw [nr_pair,nr_pair]
  by_cases h : x%3=0 <;> by_cases k : y%3=0 <;>
    simp [nr,res,List.filter_cons,h,k] <;> omega

private theorem same_shape {Z K : List Int} {zs ks : List Nat}
    (p : (zs,ks) ∈ table) (z : Z.Perm (signs zs)) (ev : ∀ t ∈ Z, t%2=0)
    (k : K.Perm (0 :: signs ks)) (n : nr 0 K ≤ 16) :
    Shape ((base zs:Int)+18) Z K :=
  (shape p z ev k).resolve_right (by omega)

private theorem check_both {Z : List Int} {zs ks ls : List Nat} {d e : Int}
    {B : List Int} (pz : Z.Perm (signs zs)) (ev : ∀ t ∈ Z, t%2=0)
    (p : (zs,ks) ∈ table) (pk : (d::(-d)::B).Perm (0 :: signs ks))
    (s : (zs,ls) ∈ table) (pl : (e::(-e)::B).Perm (0 :: signs ls))
    (n : nr 0 (d::e::B) ≤ 16) :
    Shape ((base zs:Int)+18) Z (d::(-d)::B) ∧
    Shape ((base zs:Int)+18) Z (e::(-e)::B) := by
  have t := nr_mean d e B
  have h : nr 0 (d::(-d)::B) ≤ 16 ∨ nr 0 (e::(-e)::B) ≤ 16 := by omega
  have u : signs zs = band ((base zs:Int)+18) := by
    have v : test zs ks = true := List.all_eq_true.mp checked _ p
    have w : test zs ls = true := List.all_eq_true.mp checked _ s
    have f : (signs zs).all (fun t => t%2==0) = true :=
      List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (ev _ (pz.symm.subset ht)))
    simp only [test,f,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,← nr_perm pk,← nr_perm pl] at v w
    rcases v with ⟨⟨⟨_,l⟩,_⟩,_⟩|r
    · exact l
    rcases w with ⟨⟨⟨_,l⟩,_⟩,_⟩|r'
    · exact l
    omega
  have check : table.all (fun v =>
      !(signs v.1 == band ((base v.1:Int)+18)) || decide (nr 0 (0 :: signs v.2) ≤ 16)) = true := by
    decide +kernel
  have aux (l : List Nat) (hl : (zs,l) ∈ table) : nr 0 (0 :: signs l) ≤ 16 := by
    have m := List.all_eq_true.mp check _ hl
    simpa [u] using m
  exact ⟨same_shape p pz ev pk (by rw [nr_perm pk]; exact aux _ p),
    same_shape s pz ev pl (by rw [nr_perm pl]; exact aux _ s)⟩

theorem Completed.frame {Z R K : List Int} {h : Int} (c : Completed Z R K h)
    (n : nr 0 K ≤ 16) :
    ∃ A : Int, (20 ≤ A ∧ A ≤ 36 ∧ A%2=0) ∧ Z.Perm (band A) ∧
      core ⊆ K ∧ ∀ t ∈ K, InFrame A t := by
  obtain ⟨zs,ks,p,z,alt⟩ := c.squares
  refine ⟨(base zs:Int)+18,?_⟩
  rcases alt with k|⟨x,hx,B,ls,_,_,pk,k,s,l⟩
  · exact same_shape p z c.pz k n
  rw [nr_perm pk] at n
  obtain ⟨⟨b,px,u,v⟩,⟨_,_,u',v'⟩⟩ := check_both z c.pz p k s l n
  refine ⟨b,px,?_,?_⟩
  · intro t ht
    apply pk.symm.subset
    have k1 := u ht
    have k2 := u' ht
    simp only [List.mem_cons] at k1 k2 ⊢
    have ne : x ≠ 0 := by
      intro e
      subst x
      exact symmetric_no_zero c.nz c.sz (by rw [c.lz]) hx
    rcases k1 with e|e|e
    · exact .inl e
    · rcases k2 with f|f|f
      · exact .inr (.inl f)
      · omega
      · exact .inr (.inr f)
    · exact .inr (.inr e)
  · intro t ht
    have m := pk.subset ht
    simp only [List.mem_cons] at m
    rcases m with e|e|e
    · subst t; exact v _ (.head _)
    · subst t; exact v' _ (.head _)
    · exact v t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))

end Queen75.Third
