import Queen75.Rect39Zero
import Queen75.Rect39Mixed

/-!
# Power sums in integral coordinates

Rows are still centred at the board centre. A,B,S are the sums of
T,R,Y. D is the sum of the first-colour labels. U,V are the sums
of the coordinates of second-colour queens. The next seven fields
hold second powers and the lower-case fields hold third powers.
-/
namespace Queen75.Rect39
open Queen75.ZI
open Queen75.Even (sq)

structure Raw where
  A : Int
  S : Int
  B : Int
  D : Int
  U : Int
  V : Int
  X : Int
  T : Int
  Y : Int
  R : Int
  H : Int
  J : Int
  K : Int
  t : Int
  y : Int
  r : Int
  h : Int
  j : Int
  k : Int

variable {X T Y R H J K : List Int}

def data (X T Y R H J K : List Int) (u : Int) : Raw :=
  ⟨T.sum,Y.sum,R.sum,H.sum,u,J.sum+u,sq X,sq T,sq Y,sq R,sq H,sq J,sq K,
   cube T,cube Y,cube R,cube H,cube J,cube K⟩

theorem Grid.cu (g : Grid X T Y R H J K) : cube X = 0 :=
  Full.odd_sum g.nx g.xx (fun z => z^3) (by intro z; int_ring)

private theorem join {l m : List Int} (nl : l.Nodup) (nm : m.Nodup)
    (p : ∃ i : Int, (∀ x ∈ l, x%2=i) ∧ (∀ y ∈ m, y%2=1-i)) :
    (l ++ m).Nodup := by
  obtain ⟨i,h,k⟩ := p
  rw [List.Nodup,List.pairwise_append]
  refine ⟨nl,nm,?_⟩
  intro x hx y hy e
  have := h _ hx
  have := k _ hy
  omega

theorem Grid.nxt (g : Grid X T Y R H J K) : (X ++ T).Nodup := join g.nx g.nt g.px

theorem Grid.nyr (g : Grid X T Y R H J K) : (Y ++ R).Nodup := join g.ny g.nr g.py

theorem Grid.whole (g : Grid X T Y R H J K) : Cover (X ++ T) (Y ++ R) (H ++ J) (H ++ K) := by
  intro x hx y hy
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · exact (g.xy x hx y hy).imp (fun m => List.mem_append.mpr (.inl m))
      (fun m => List.mem_append.mpr (.inl m))
  · exact (g.xr x hx y hy).imp (fun m => List.mem_append.mpr (.inr m))
      (fun m => List.mem_append.mpr (.inr m))
  · exact (g.ty x hx y hy).imp (fun m => List.mem_append.mpr (.inr m))
      (fun m => List.mem_append.mpr (.inr m))
  · exact (g.tr x hx y hy).imp (fun m => List.mem_append.mpr (.inl m))
      (fun m => List.mem_append.mpr (.inl m))

end Queen75.Rect39
