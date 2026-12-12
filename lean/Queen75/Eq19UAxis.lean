import Queen75.Eq19UMinor
import Queen75.UnequalDiscriminant
import Queen75.UnequalMatch
import Queen75.UnequalPairs

/-! IV.3. Coupled interpolation through order four restricts all
four axes to a finite list of shapes. -/
namespace Queen75.Unequal
open ZI Even
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

variable {r u x y d s f g : List Int} {m : Bool} {h : Nat} {W : Int}

private theorem positive_axes
    (mem : (r,u,m,h,W) ∈ smallCandidates)
    (par : ∀ z ∈ r, (z+(h:Int))%2=1)
    (mx : Minor x) (my : Minor y) (sx : x.sum = if m then y.sum else -y.sum)
    (sy : y.sum=h) (px : Power m (sq r) W x) (py : Power m (sq r) W y) :
    ∃ X Y, x.Perm X ∧ y.Perm Y ∧ (r,u,X,Y) ∈ shapes ∧
       (r,u,reflect X,reflect Y) ∈ shapes := by
  have ha := py.two
  have hb := py.three
  have hc := py.four
  rw [sy] at ha hb hc
  obtain ⟨ys,hy,sh⟩ := find_model mem par ha hb hc (sq_ge y) my.fourth
  have uy := model_complete my.nx my.lx sy rfl rfl rfl
    (fun z hz => (my.px z hz).trans (by rw [sy])) my.bx hy
  have usex (z : List Int) (mz : Minor z) (tz : z.sum=y.sum)
      (pz : Power m (sq r) W z) : z.Perm ys := by
    have a := pz.two
    have b := pz.three
    have c := pz.four
    rw [tz,sy] at a b c
    apply model_complete mz.nx mz.lx (tz.trans sy) _ _ _ _ mz.bx hy
    · omega
    · omega
    · omega
    · intro q hq
      rw [mz.px q hq,tz,sy]
  have ux : x.Perm (alt m ys) := by
    cases m with
    | true => exact usex x mx sx px
    | false =>
      apply negative_perm
      exact usex _ mx.flip (by rw [negsum,sx]; simp) px.flip
  rcases sh with he|⟨ha,hb⟩
  · have e := uy.length_eq
    rw [he,my.lx] at e
    contradiction
  · exact ⟨_,_,ux,uy,ha,by cases m <;> exact hb⟩

theorem axis_models
    (mem : (r,u,m,h,W) ∈ smallCandidates)
    (par : ∀ z ∈ r, (z+(h:Int))%2=1)
    (mx : Minor x) (my : Minor y) (sx : x.sum = if m then y.sum else -y.sum)
    (sy : y.sum.natAbs=h) (px : Power m (sq r) W x) (py : Power m (sq r) W y) :
    ∃ X Y, (r,u,X,Y) ∈ shapes ∧ x.Perm X ∧ y.Perm Y := by
  by_cases e : y.sum≥0
  · obtain ⟨X,Y,ux,uy,sh,_⟩ := positive_axes mem par mx my sx (by omega) px py
    exact ⟨X,Y,sh,ux,uy⟩
  · have t : (x.map Neg.neg).sum = if m then (y.map Neg.neg).sum else -(y.map Neg.neg).sum := by
      rw [negsum,negsum,sx]
      cases m <;> simp
    obtain ⟨X,Y,ux,uy,_,sh⟩ := positive_axes mem par mx.flip my.flip t
      (by rw [negsum]; omega) px.flip py.flip
    exact ⟨_,_,sh,negative_perm ux,negative_perm uy⟩

theorem Centred.axes (c : Centred r u x y d s f g) :
    ∃ R U X Y, (R,U,X,Y) ∈ shapes ∧ r.Perm R ∧ u.Perm U ∧ x.Perm X ∧ y.Perm Y := by
  have hp := centered_rows c.one c.two c.sr c.su
  obtain ⟨ar,au,sqr⟩ := major_moments hp c.sr c.su
  obtain ⟨R,U,mem,pr,pu⟩ := pairs_complete c.one.nx c.two.nx c.one.lx c.two.lx
    c.sr c.su c.pr c.pu ar au sqr
  have cov : Cover R U d s :=
    fun a ha b hb => c.big a (pr.mem_iff.mpr ha) b (pu.mem_iff.mpr hb)
  have mv := matched mem cov (by rw [c.ld,c.ls]; decide)
  obtain ⟨p,major,minor⟩ := c.par
  have mr : ∀ z ∈ r, z%2=p := fun z hz => major z (List.mem_append_left _ hz)
  have mx : ∀ z ∈ x, z%2=(p+1)%2 := by
    intro z hz
    have := minor z (List.mem_append_left _ hz); omega
  have my : ∀ z ∈ y, z%2=(p+1)%2 := by
    intro z hz
    have := minor z (List.mem_append_right _ hz); omega
  have z0 := zero_label_sum (p:=p) hp c.one c.sr
    (fun z hz => by have := mr z hz; omega) my
    (fun z hz => c.pf z (List.mem_append_left _ hz))
    (fun z hz => c.pf z (List.mem_append_right _ hz))
  obtain ⟨m,sx,r4,dr,px,py⟩ := both_powers c.one c.two c.sr c.su sqr hp z0
  obtain ⟨ax,_⟩ := minor_of_width c.two.ny c.two.ly c.one.lx c.sr c.wr mx
  obtain ⟨ay,sy⟩ := minor_of_width c.one.ny c.one.ly c.two.lx c.su c.wu my
  have qr : sq r=sq R := perm_sum (pr.map _)
  have qu : sq u=sq U := perm_sum (pu.map _)
  have vr : fourth r=fourth R := perm_sum (pr.map _)
  have vu : fourth u=fourth U := perm_sum (pu.map _)
  rw [qr,qu] at sqr
  rw [vr,vu] at r4
  rw [qr,vr] at dr
  rw [qr] at px py
  have e : y.sum^2=(y.sum.natAbs:Int)^2 := by
    rw [show y.sum^2=y.sum*y.sum by int_ring,← Int.natAbs_mul_self,Int.ofNat_mul]
    int_ring
  unfold discR at dr
  rw [e] at dr
  have hd := disc_cases (m:=m) mv sqr r4 ay.hbound (sq_ge g) dr
  have par : ∀ z ∈ R, (z+(y.sum.natAbs:Int))%2=1 := by
    intro z hz
    have := mr z (pr.mem_iff.mpr hz)
    omega
  obtain ⟨X,Y,hs,tx,ty⟩ := axis_models hd par ax ay sx rfl px py
  exact ⟨R,U,X,Y,hs,pr,pu,tx,ty⟩

end Queen75.Unequal
