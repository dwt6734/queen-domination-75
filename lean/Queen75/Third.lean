import Queen75.NineCases
import Queen75.ThirdBand
import Queen75.ThirdChains

/-!
# The two remaining 20 by 19 profiles

This file reduces arbitrary placements with the indicated profiles to
the geometric alternatives of Part III. The alternatives retain the
original placement. Excluding them remains a separate obligation.
-/
namespace Queen75.Third
open Queen75.Imbalance

def IsThird (qs : List Cell) : Prop :=
  profile qs = ((20,17),(19,18)) ∨ profile qs = ((20,18),(19,18))

theorem of_profile {qs : List Cell} (ok : Legal 75 qs) (n : qs.length=38)
    (dom : Dominates 75 qs) (p : IsThird qs) :
    ∃ (i j : Nat) (a : Int), Start qs i j a := by
  have b := balanced38 ok dom n
  simp only [IsThird,profile,sizes,Prod.mk.injEq] at p
  obtain ⟨i,ci,x,t⟩ : ∃ i : Nat, i≤1 ∧ vc qs i=20 ∧
      (vc qs (1-i)=17 ∨ vc qs (1-i)=18) := by
    by_cases h : vc qs 0=20
    · exact ⟨0,by decide,h,by simp; omega⟩
    · exact ⟨1,by decide,by omega,by simp; omega⟩
  obtain ⟨j,rj,y,r⟩ : ∃ j : Nat, j≤1 ∧ vr qs j=19 ∧ vr qs (1-j)=18 := by
    by_cases h : vr qs 0=19
    · exact ⟨0,by decide,h,by simp; omega⟩
    · exact ⟨1,by decide,by omega,by simp; omega⟩
  exact ⟨i,j,start ok dom b ci rj x t y r⟩

def Regular (qs : List Cell) (i j : Nat) (a z r d s : Int) : Prop :=
  Rectangles qs i j a z r d s ∧
  (part4 (R qs j) r).length=10 ∧ (part4 (R qs j) (r+2)).length=8 ∧
  (part4 (D qs i j a) d).length=9 ∧ (part4 (S qs i j a) s).length=9 ∧
  ∃ u v g : Int, u%2=1 ∧ v%2=0 ∧ (g=u ∨ g= -u) ∧
    (g=1 ∨ g=3) ∧ (∃ A : Int, 9*g<A ∧ A≤37 ∧ A%2=1 ∧
      (moved (part4 (X qs i a) z) u).Perm (signedChain (A-g) g) ∧
      (X qs i a).Perm (fullChain A g)) ∧
    Normalized (X qs i a) (moved (part4 (X qs i a) z) u)
      (moved (part4 (R qs j) (r+2)) v) (moved (part4 (D qs i j a) d) (v-u)) g ∧
    (∀ t : Int, t ∈ moved (part4 (R qs j) r) v ↔ t ∈ moved (part4 (X qs i a) z) u) ∧
    (∀ t : Int, t ∈ moved (part4 (S qs i j a) s) (v+u) ↔
      t ∈ moved (part4 (D qs i j a) d) (v-u))

def Unbalanced (qs : List Cell) (i j : Nat) (a z r d s : Int) : Prop :=
  Rectangles qs i j a z r d s ∧ (T qs i a).length=17 ∧
  (part4 (R qs j) r).length=9 ∧ (part4 (R qs j) (r+2)).length=9 ∧
  (((part4 (D qs i j a) d).length=8 ∧ (part4 (S qs i j a) s).length=10) ∨
   ((part4 (D qs i j a) d).length=10 ∧ (part4 (S qs i j a) s).length=8))

theorem classify {qs : List Cell} (ok : Legal 75 qs) (n : qs.length=38)
    (dom : Dominates 75 qs) (p : IsThird qs) :
    ∃ (i j : Nat) (a : Int),
      (∃ q h A : Int, Band qs i j a q h A) ∨
      (∃ z r d s : Int, Regular qs i j a z r d s) ∨
      (∃ z r d s : Int, Unbalanced qs i j a z r d s) := by
  obtain ⟨i,j,a,b⟩ := of_profile ok n dom p
  refine ⟨i,j,a,?_⟩
  rcases b.types with ev|o
  · exact .inl (b.band ev)
  obtain ⟨z,r,d,s,w⟩ := b.rectangles o
  rcases w.alternative with ⟨l,k,m,t⟩|exc
  · obtain ⟨u,v,g,pu,pv,pg,c,f1,f2⟩ := w.normalize m
    exact .inr (.inl ⟨z,r,d,s,w,l,k,m,t,u,v,g,pu,pv,pg,c.steps,
      c.columns b.ax.nd b.ax.size,c,f1,f2⟩)
  · exact .inr (.inr ⟨z,r,d,s,w,exc⟩)

theorem exclude
    (even : ∀ qs i j a q h A, ¬ Band qs i j a q h A)
    (reg : ∀ qs i j a z r d s, ¬ Regular qs i j a z r d s)
    (exc : ∀ qs i j a z r d s, ¬ Unbalanced qs i j a z r d s) :
    ExcludePattern ((20,17),(19,18)) ∧ ExcludePattern ((20,18),(19,18)) := by
  have all (qs : List Cell) (ok : Legal 75 qs) (n : qs.length=38) (p : IsThird qs)
      (dom : Dominates 75 qs) : False := by
    obtain ⟨i,j,a,alt⟩ := classify ok n dom p
    rcases alt with ⟨q,h,A,e⟩|⟨z,r,d,s,w⟩|⟨z,r,d,s,w⟩
    · exact even _ _ _ _ _ _ _ e
    · exact reg _ _ _ _ _ _ _ _ w
    · exact exc _ _ _ _ _ _ _ _ w
  exact ⟨fun qs ok n p => all qs ok n (.inl p),fun qs ok n p => all qs ok n (.inr p)⟩

end Queen75.Third
