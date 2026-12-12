import Std

/-!
Appendix A.1, with coordinates in [-37,37] and doubled diagonal labels.
The list of queens may have repeats. No joint search of coordinate sets
or placements is used. All finite checks are closed arithmetic identities.
-/

namespace Queen75
namespace Even
abbrev Point := Int × Int

def X (qs : List Point) := qs.map Prod.fst
def Y (qs : List Point) := qs.map Prod.snd
def D (qs : List Point) := qs.map (fun p => p.1 - p.2)
def S (qs : List Point) := qs.map (fun p => p.1 + p.2)
def sq (l : List Int) := (l.map (fun z => z*z)).sum

def axes : List Int := (List.range 37).map fun (i : Nat) => 2*(i : Int) - 36

/-- All squares of odd coordinates must be covered by diagonals. -/
def Strict (d s : List Int) : Prop :=
  ∀ x y : Int, -37 ≤ x → x ≤ 37 → -37 ≤ y → y ≤ 37 →
    x%2 = 1 → y%2 = 1 → x-y ∈ d ∨ x+y ∈ s

def InBoard (qs : List Point) : Prop :=
  ∀ p ∈ qs, -37 ≤ p.1 ∧ p.1 ≤ 37 ∧ -37 ≤ p.2 ∧ p.2 ≤ 37

theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem extraction (l m : List Int) (hn : l.Nodup) (h : l ⊆ m) :
    ∃ r, m.Perm (l ++ r) := by
  induction l generalizing m with
  | nil => exact ⟨m, List.Perm.refl _⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have h₁ : a ∈ m := h (by simp)
    have h₂ : l ⊆ m.erase a := by
      intro z hz
      have hne : z ≠ a := by intro he; exact ha (he ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (h (List.mem_cons_of_mem _ hz))
    obtain ⟨r,hr⟩ := ih _ hl h₂
    exact ⟨r,(List.perm_cons_erase h₁).trans (.cons _ hr)⟩

theorem size {l m : List Int} (hn : l.Nodup) (h : l ⊆ m) :
    l.length ≤ m.length := by
  obtain ⟨r,hr⟩ := extraction l m hn h
  have := hr.length_eq
  rw [List.length_append] at this
  omega

theorem one_extra {l m : List Int} (hn : l.Nodup) (h : l ⊆ m)
    (hl : l.length = 37) (hm : m.length = 38) (hz : l.sum = 0) :
    m.Perm (m.sum :: l) ∧ sq m = m.sum*m.sum + sq l := by
  obtain ⟨r,hr⟩ := extraction l m hn h
  have he := hr.length_eq
  rw [List.length_append] at he
  have hr1 : r.length = 1 := by omega
  match r with
  | [] => contradiction
  | [x] =>
    have hp : m.Perm (x :: l) := hr.trans List.perm_append_comm
    have hs := perm_sum hp
    rw [List.sum_cons, hz, Int.add_zero] at hs
    rw [hs]
    exact ⟨hp, perm_sum (hp.map (fun z => z*z))⟩
  | _::_::_ => simp only [List.length_cons] at hr1; omega

theorem axes_nodup : axes.Nodup := by
  unfold axes List.Nodup
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range

private theorem missing_corner (qs : List Point) (hlen : qs.length = 38)
    (hx : axes ⊆ X qs) (hneg : -37 ∈ X qs) (hpos : 37 ∈ X qs) : False := by
  obtain ⟨hp,_⟩ := one_extra axes_nodup hx (by decide)
    (by simp [X,hlen]) (by decide)
  have h₁ := hp.subset hneg
  have h₂ := hp.subset hpos
  have h₃ : (-37:Int) ∉ axes := by decide
  have h₄ : (37:Int) ∉ axes := by decide
  simp only [List.mem_cons,h₃,h₄,or_false] at h₁ h₂
  omega

private theorem zeros (qs : List Point) (hb : InBoard qs)
    (hlen : qs.length = 38) (hx : axes ⊆ X qs)
    (hc : Strict (D qs) (S qs)) : 0 ∈ D qs ∧ 0 ∈ S qs := by
  constructor
  · by_cases h : 0 ∈ D qs
    · exact h
    · exfalso
      apply missing_corner qs hlen hx
      · have hh := hc (-37) (-37) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        have hh' : (-74 : Int) ∈ S qs := hh.resolve_left h
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hh'
        have := hb p hp
        exact List.mem_map.mpr ⟨p,hp,by omega⟩
      · have hh := hc 37 37 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        have hh' : (74 : Int) ∈ S qs := hh.resolve_left h
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hh'
        have := hb p hp
        exact List.mem_map.mpr ⟨p,hp,by omega⟩
  · by_cases h : 0 ∈ S qs
    · exact h
    · exfalso
      apply missing_corner qs hlen hx
      · have hh := hc (-37) 37 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        have hh' : (-74 : Int) ∈ D qs := hh.resolve_right h
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hh'
        have := hb p hp
        exact List.mem_map.mpr ⟨p,hp,by omega⟩
      · have hh := hc 37 (-37) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        have hh' : (74 : Int) ∈ D qs := hh.resolve_right h
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hh'
        have := hb p hp
        exact List.mem_map.mpr ⟨p,hp,by omega⟩

/-- E k and O k are twice the labels in E_a and O_a for a=k+1. -/
def E (k : Nat) := (List.range (2*k+1)).map
  fun (i : Nat) => 4*((i:Int)-(k:Int))
def O (k : Nat) := (List.range (36-2*k)).map
  fun (i : Nat) => 4*(i:Int) - 70 + 4*(k:Int)

theorem blocks_nodup (k j : Nat) : (E k ++ O j).Nodup := by
  unfold E O List.Nodup
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range
  · exact List.Pairwise.imp (fun {a b} h => by omega) List.nodup_range
  · intro x hx y hy
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    omega

theorem extendE {d : List Int} {k : Nat} (sub : E k ⊆ d)
    (hp : 4*(k:Int)+4 ∈ d) (hn : -4*(k:Int)-4 ∈ d) :
    E (k+1) ⊆ d := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  by_cases h0 : i = 0
  · rw [show 4*((i:Int)-((k+1:Nat):Int)) = -4*(k:Int)-4 by omega]; exact hn
  by_cases h1 : i = 2*k+2
  · rw [show 4*((i:Int)-((k+1:Nat):Int)) = 4*(k:Int)+4 by omega]; exact hp
  apply sub
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private theorem force_odd {d s : List Int} (hc : Strict d s)
    (k : Nat) (h : 4*(k:Int)+4 ∉ d ∨ -4*(k:Int)-4 ∉ d) :
    O k ⊆ s := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hi
  rcases h with h|h
  · have hh := hc (2*(i:Int)-33+4*(k:Int)) (2*(i:Int)-37) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 2*(i:Int)-33+4*(k:Int)-(2*(i:Int)-37) = 4*(k:Int)+4 by omega,
        show 2*(i:Int)-33+4*(k:Int)+(2*(i:Int)-37) = 4*(i:Int)-70+4*(k:Int) by omega] at hh
    exact hh.resolve_left h
  · have hh := hc (2*(i:Int)-37) (2*(i:Int)-33+4*(k:Int)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 2*(i:Int)-37-(2*(i:Int)-33+4*(k:Int)) = -4*(k:Int)-4 by omega,
        show 2*(i:Int)-37+(2*(i:Int)-33+4*(k:Int)) = 4*(i:Int)-70+4*(k:Int) by omega] at hh
    exact hh.resolve_left h

private theorem cutoff {d s : List Int} (hc : Strict d s) (hz : 0 ∈ d) :
    ∃ k, k ≤ 18 ∧ E k ⊆ d ∧ O k ⊆ s := by
  have aux (n : Nat) (hn : n ≤ 18) :
      (∃ k, k ≤ 18 ∧ E k ⊆ d ∧ O k ⊆ s) ∨ E n ⊆ d := by
    induction n with
    | zero =>
      right
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hi
      have he : 4*((i:Int)-((0:Nat):Int)) = 0 := by omega
      rw [he]
      exact hz
    | succ n ih =>
      rcases ih (by omega) with h | sub
      · exact Or.inl h
      by_cases hp : 4*(n:Int)+4 ∈ d
      · by_cases hm : -4*(n:Int)-4 ∈ d
        · exact Or.inr (extendE sub hp hm)
        · exact Or.inl ⟨n,by omega,sub,force_odd hc n (.inr hm)⟩
      · exact Or.inl ⟨n,by omega,sub,force_odd hc n (.inl hp)⟩
  rcases aux 18 (by decide) with h|h
  · exact h
  · refine ⟨18,by decide,h,?_⟩
    intro x hx
    obtain ⟨i,hi,_⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    omega

private theorem strict_swap {d s : List Int} (h : Strict d s) : Strict s d := by
  intro x y hx hX hy hY hxo hyo
  have hh := h x (-y) hx hX (by omega) (by omega) hxo (by omega)
  rw [show x-(-y) = x+y by omega, show x+(-y) = x-y by omega] at hh
  exact hh.symm

private theorem blocks {d s : List Int} (hd : d.length = 38)
    (hs : s.length = 38) (hz : 0 ∈ d ∧ 0 ∈ s) (hc : Strict d s) :
    ∃ k, k ≤ 18 ∧ E k ++ O k ⊆ d ∧ E k ++ O k ⊆ s := by
  obtain ⟨k,hk,hkd,hks⟩ := cutoff hc hz.1
  obtain ⟨j,hj,hjs,hjd⟩ := cutoff (strict_swap hc) hz.2
  have h₁ : E k ++ O j ⊆ d := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hkd h) (fun h => hjd h)
  have h₂ : E j ++ O k ⊆ s := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hjs h) (fun h => hks h)
  have ha := size (blocks_nodup k j) h₁
  have hb := size (blocks_nodup j k) h₂
  simp only [E,O,List.length_append,List.length_map,List.length_range] at ha hb
  have : j = k := by omega
  subst j
  exact ⟨k,hk,h₁,h₂⟩

theorem energy (qs : List Point) :
    (D qs).sum = (X qs).sum - (Y qs).sum ∧
    (S qs).sum = (X qs).sum + (Y qs).sum ∧
    sq (D qs) + sq (S qs) = 2*(sq (X qs) + sq (Y qs)) := by
  induction qs with
  | nil => decide
  | cons p l ih =>
    simp only [D, S, X, Y, sq, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.sub_mul,Int.add_mul,Int.mul_sub,Int.mul_sub,Int.mul_add,Int.mul_add]
    omega

/- The list energies in (2), at doubled scale. Only the 19 cutoff values
    are used. This calculation does not enumerate boards or queen positions. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reference (k : Nat) (hk : k ≤ 18) :
    (E k ++ O k).sum = 0 ∧ sq (E k ++ O k) ≠ 33744 := by
  have h : (List.range 19).all (fun i =>
      decide ((E i ++ O i).sum = 0 ∧ sq (E i ++ O i) ≠ 33744)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

/-- A strict odd--odd diagonal cover with all even lines occupied on a 75 by
    75 board cannot be realised by 38 queens (Appendix A.1.1). -/
theorem no_strict_cover (qs : List Point) (hb : InBoard qs)
    (hlen : qs.length = 38) (hx : axes ⊆ X qs) (hy : axes ⊆ Y qs) :
    ¬ Strict (D qs) (S qs) := by
  intro hc
  have hd : (D qs).length = 38 := by simp [D,hlen]
  have hs : (S qs).length = 38 := by simp [S,hlen]
  obtain ⟨k,hk,hkd,hks⟩ := blocks hd hs (zeros qs hb hlen hx hc) hc
  obtain ⟨h0,hne⟩ := reference k hk
  have hl : (E k ++ O k).length = 37 := by
    simp only [E,O,List.length_append,List.length_map,List.length_range]
    omega
  have hp := (one_extra (blocks_nodup k k) hkd hl hd h0).2
  have hq := (one_extra (blocks_nodup k k) hks hl hs h0).2
  have hX := (one_extra axes_nodup hx (by decide) (by simp [X,hlen]) (by decide)).2
  have hY := (one_extra axes_nodup hy (by decide) (by simp [Y,hlen]) (by decide)).2
  obtain ⟨hd',hs',he⟩ := energy qs
  rw [hd',Int.sub_mul,Int.mul_sub,Int.mul_sub] at hp
  rw [hs',Int.add_mul,Int.mul_add,Int.mul_add] at hq
  have hA : sq axes = 16872 := by decide
  omega
end Even
end Queen75
