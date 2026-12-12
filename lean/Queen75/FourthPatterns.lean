import Queen75.FourthPatternData
import Queen75.FourthMatch

/-!
# Eliminating 59 of the 86 common-label triples by mixed rectangles

Each rejected row has a matching for the full rectangle. For the case
with two omissions, a matching either avoids the missing row outright
or uses some points of the other rectangle, avoiding its missing column.
All 100 pairs of omitted values are allowed, including equal omissions.
-/
namespace Queen75.Large.Paired
open Queen75.ZI Queen75.Radii Queen75.Large.Central

def Mixed (w v f g : List Int) : Prop :=
  Cover w v f g ∨
    ∃ m ∈ v, ∃ n ∈ v, Cover w (v.erase n) f g ∧ Cover (v.erase m) w f g

private def valid (es : Edges) : Bool :=
  decide (es.length = 21 ∧ (es.map diff).Nodup ∧ (es.map add).Nodup)

private def direct (w v : List Int) (e : Int × Int) : Bool :=
  w.contains e.1 && v.contains e.2

private def check (w v : List Int) (cs : List Edges) : Bool :=
  cs.all valid && cs.any (fun es => es.all (direct w v)) &&
    v.all fun n =>
      cs.any (fun es => es.all (direct w (v.erase n))) ||
      v.all fun m => cs.any (fun es => es.all fun e =>
        direct w (v.erase n) e || direct (v.erase m) w e)

private def each (ts : List Triple) (cs : List (List Edges)) : Bool :=
  match ts,cs with
  | [],[] => true
  | (w,v,k)::ts,[]::cs => remaining.contains (w,v,k) && each ts cs
  | (w,v,_)::ts,(e::es)::cs => check (signs w) (signs v) (e::es) && each ts cs
  | _,_ => false

private theorem skip {w v f g : List Int} {e : Int × Int} (cov : Cover w v f g)
    (he : direct w v e = true) : diff e ∈ f ∨ add e ∈ g := by
  simp [direct] at he
  exact cov _ he.1 _ he.2

private theorem reject {w v f g : List Int} (budget : f.length + g.length ≤ 20)
    (mixed : Mixed w v f g) {cs : List Edges} (ok : check w v cs = true) : False := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨all,full⟩,few⟩ := ok
  have bad (es : Edges) (m : es ∈ cs) (hit : ∀ e ∈ es, diff e ∈ f ∨ add e ∈ g) : False := by
    have test := List.all_eq_true.mp all es m
    rw [valid,decide_eq_true_eq] at test
    have h := match_bound test.2.1 test.2.2 hit
    omega
  rcases mixed with h|⟨m,hm,n,hn,l,r⟩
  · obtain ⟨es,h,ok⟩ := List.any_eq_true.mp full
    exact bad es h (fun e he => skip (by assumption) (List.all_eq_true.mp ok e he))
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp few n hn) with s|s
  · obtain ⟨es,h,ok⟩ := List.any_eq_true.mp s
    exact bad es h (fun e he => skip l (List.all_eq_true.mp ok e he))
  · obtain ⟨es,h,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp s m hm)
    apply bad es h
    intro e he
    exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok e he)).elim (skip l) (skip r)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch0_ok : each ((table.drop 0).take 10) batch0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch1_ok : each ((table.drop 10).take 10) batch1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch2_ok : each ((table.drop 20).take 10) batch2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch3_ok : each ((table.drop 30).take 10) batch3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch4_ok : each ((table.drop 40).take 10) batch4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch5_ok : each ((table.drop 50).take 10) batch5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch6_ok : each ((table.drop 60).take 10) batch6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch7_ok : each ((table.drop 70).take 10) batch7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem batch8_ok : each ((table.drop 80).take 10) batch8 = true := by decide +kernel

private theorem extract {a b k : List Nat} {f g : List Int} {ts : List Triple}
    {cs : List (List Edges)} (budget : f.length+g.length ≤ 20)
    (mixed : Mixed (signs a) (signs b) f g) (ok : each ts cs = true)
    (m : (a,b,k) ∈ ts) : (a,b,k) ∈ remaining := by
  induction ts generalizing cs with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨x,y,z⟩ := t
    cases cs with
    | nil => contradiction
    | cons es cs =>
      cases es with
      | nil =>
        rw [each,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp m with h|h
        · rw [h]
          exact List.contains_iff.mp ok.1
        · exact ih ok.2 h
      | cons e es =>
        rw [each,Bool.and_eq_true] at ok
        rcases List.mem_cons.mp m with h|h
        · cases h
          exact (reject budget mixed ok.1).elim
        · exact ih ok.2 h

theorem filter {a b k : List Nat} {f g : List Int} (budget : f.length+g.length ≤ 20)
    (mixed : Mixed (signs a) (signs b) f g) (m : (a,b,k) ∈ table) :
    (a,b,k) ∈ remaining := by
  have parts : table =
    ((table.drop 0).take 10) ++
    ((table.drop 10).take 10) ++
    ((table.drop 20).take 10) ++
    ((table.drop 30).take 10) ++
    ((table.drop 40).take 10) ++
    ((table.drop 50).take 10) ++
    ((table.drop 60).take 10) ++
    ((table.drop 70).take 10) ++
    ((table.drop 80).take 10) := by decide +kernel
  rw [parts] at m
  simp only [List.mem_append, or_assoc] at m
  rcases m with m|m
  · exact extract budget mixed batch0_ok m
  rcases m with m|m
  · exact extract budget mixed batch1_ok m
  rcases m with m|m
  · exact extract budget mixed batch2_ok m
  rcases m with m|m
  · exact extract budget mixed batch3_ok m
  rcases m with m|m
  · exact extract budget mixed batch4_ok m
  rcases m with m|m
  · exact extract budget mixed batch5_ok m
  rcases m with m|m
  · exact extract budget mixed batch6_ok m
  rcases m with m|m
  · exact extract budget mixed batch7_ok m
  exact extract budget mixed batch8_ok m

theorem Mixed.perm {w v w' v' f g : List Int} (h : Mixed w v f g)
    (pw : w.Perm w') (pv : v.Perm v') : Mixed w' v' f g := by
  rcases h with c|⟨m,hm,n,hn,l,r⟩
  · exact .inl (fun x hx y hy => c x (pw.symm.subset hx) y (pv.symm.subset hy))
  · exact .inr ⟨m,pv.subset hm,n,pv.subset hn,
      fun x hx y hy => l x (pw.symm.subset hx) y ((pv.symm.erase n).subset hy),
      fun x hx y hy => r x ((pv.symm.erase m).subset hx) y (pw.symm.subset hy)⟩

end Queen75.Large.Paired
