import Queen75.FortyPass0
import Queen75.FortyPass1
import Queen75.FortyPass2
import Queen75.FortyPass3
import Queen75.FortyExpand
import Queen75.FortyExtreme
import Queen75.FortyFinalTest

/-!
# Joining the certificates to the 40 by 37 board
-/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option Elab.async false

private theorem prepend_pass (batches : List Batch) (i : Nat)
    (a : ((batches.drop i).take 1).all screen = true)
    (b : (batches.drop (i+1)).all screen = true) :
    (batches.drop i).all screen = true := by
  have h := congrArg (fun l => l.all screen) (List.take_append_drop 1 (batches.drop i))
  simp only [List.all_append,List.drop_drop,a,b,Bool.and_self] at h
  exact h.symm

private theorem concat (batches : List Batch) (hlen : batches.length ≤ 96)
    (c0 : ((batches.drop 0).take 1).all screen = true)
    (c1 : ((batches.drop 1).take 1).all screen = true)
    (c2 : ((batches.drop 2).take 1).all screen = true)
    (c3 : ((batches.drop 3).take 1).all screen = true)
    (c4 : ((batches.drop 4).take 1).all screen = true)
    (c5 : ((batches.drop 5).take 1).all screen = true)
    (c6 : ((batches.drop 6).take 1).all screen = true)
    (c7 : ((batches.drop 7).take 1).all screen = true)
    (c8 : ((batches.drop 8).take 1).all screen = true)
    (c9 : ((batches.drop 9).take 1).all screen = true)
    (c10 : ((batches.drop 10).take 1).all screen = true)
    (c11 : ((batches.drop 11).take 1).all screen = true)
    (c12 : ((batches.drop 12).take 1).all screen = true)
    (c13 : ((batches.drop 13).take 1).all screen = true)
    (c14 : ((batches.drop 14).take 1).all screen = true)
    (c15 : ((batches.drop 15).take 1).all screen = true)
    (c16 : ((batches.drop 16).take 1).all screen = true)
    (c17 : ((batches.drop 17).take 1).all screen = true)
    (c18 : ((batches.drop 18).take 1).all screen = true)
    (c19 : ((batches.drop 19).take 1).all screen = true)
    (c20 : ((batches.drop 20).take 1).all screen = true)
    (c21 : ((batches.drop 21).take 1).all screen = true)
    (c22 : ((batches.drop 22).take 1).all screen = true)
    (c23 : ((batches.drop 23).take 1).all screen = true)
    (c24 : ((batches.drop 24).take 1).all screen = true)
    (c25 : ((batches.drop 25).take 1).all screen = true)
    (c26 : ((batches.drop 26).take 1).all screen = true)
    (c27 : ((batches.drop 27).take 1).all screen = true)
    (c28 : ((batches.drop 28).take 1).all screen = true)
    (c29 : ((batches.drop 29).take 1).all screen = true)
    (c30 : ((batches.drop 30).take 1).all screen = true)
    (c31 : ((batches.drop 31).take 1).all screen = true)
    (c32 : ((batches.drop 32).take 1).all screen = true)
    (c33 : ((batches.drop 33).take 1).all screen = true)
    (c34 : ((batches.drop 34).take 1).all screen = true)
    (c35 : ((batches.drop 35).take 1).all screen = true)
    (c36 : ((batches.drop 36).take 1).all screen = true)
    (c37 : ((batches.drop 37).take 1).all screen = true)
    (c38 : ((batches.drop 38).take 1).all screen = true)
    (c39 : ((batches.drop 39).take 1).all screen = true)
    (c40 : ((batches.drop 40).take 1).all screen = true)
    (c41 : ((batches.drop 41).take 1).all screen = true)
    (c42 : ((batches.drop 42).take 1).all screen = true)
    (c43 : ((batches.drop 43).take 1).all screen = true)
    (c44 : ((batches.drop 44).take 1).all screen = true)
    (c45 : ((batches.drop 45).take 1).all screen = true)
    (c46 : ((batches.drop 46).take 1).all screen = true)
    (c47 : ((batches.drop 47).take 1).all screen = true)
    (c48 : ((batches.drop 48).take 1).all screen = true)
    (c49 : ((batches.drop 49).take 1).all screen = true)
    (c50 : ((batches.drop 50).take 1).all screen = true)
    (c51 : ((batches.drop 51).take 1).all screen = true)
    (c52 : ((batches.drop 52).take 1).all screen = true)
    (c53 : ((batches.drop 53).take 1).all screen = true)
    (c54 : ((batches.drop 54).take 1).all screen = true)
    (c55 : ((batches.drop 55).take 1).all screen = true)
    (c56 : ((batches.drop 56).take 1).all screen = true)
    (c57 : ((batches.drop 57).take 1).all screen = true)
    (c58 : ((batches.drop 58).take 1).all screen = true)
    (c59 : ((batches.drop 59).take 1).all screen = true)
    (c60 : ((batches.drop 60).take 1).all screen = true)
    (c61 : ((batches.drop 61).take 1).all screen = true)
    (c62 : ((batches.drop 62).take 1).all screen = true)
    (c63 : ((batches.drop 63).take 1).all screen = true)
    (c64 : ((batches.drop 64).take 1).all screen = true)
    (c65 : ((batches.drop 65).take 1).all screen = true)
    (c66 : ((batches.drop 66).take 1).all screen = true)
    (c67 : ((batches.drop 67).take 1).all screen = true)
    (c68 : ((batches.drop 68).take 1).all screen = true)
    (c69 : ((batches.drop 69).take 1).all screen = true)
    (c70 : ((batches.drop 70).take 1).all screen = true)
    (c71 : ((batches.drop 71).take 1).all screen = true)
    (c72 : ((batches.drop 72).take 1).all screen = true)
    (c73 : ((batches.drop 73).take 1).all screen = true)
    (c74 : ((batches.drop 74).take 1).all screen = true)
    (c75 : ((batches.drop 75).take 1).all screen = true)
    (c76 : ((batches.drop 76).take 1).all screen = true)
    (c77 : ((batches.drop 77).take 1).all screen = true)
    (c78 : ((batches.drop 78).take 1).all screen = true)
    (c79 : ((batches.drop 79).take 1).all screen = true)
    (c80 : ((batches.drop 80).take 1).all screen = true)
    (c81 : ((batches.drop 81).take 1).all screen = true)
    (c82 : ((batches.drop 82).take 1).all screen = true)
    (c83 : ((batches.drop 83).take 1).all screen = true)
    (c84 : ((batches.drop 84).take 1).all screen = true)
    (c85 : ((batches.drop 85).take 1).all screen = true)
    (c86 : ((batches.drop 86).take 1).all screen = true)
    (c87 : ((batches.drop 87).take 1).all screen = true)
    (c88 : ((batches.drop 88).take 1).all screen = true)
    (c89 : ((batches.drop 89).take 1).all screen = true)
    (c90 : ((batches.drop 90).take 1).all screen = true)
    (c91 : ((batches.drop 91).take 1).all screen = true)
    (c92 : ((batches.drop 92).take 1).all screen = true)
    (c93 : ((batches.drop 93).take 1).all screen = true)
    (c94 : ((batches.drop 94).take 1).all screen = true)
    (c95 : ((batches.drop 95).take 1).all screen = true)
    : batches.all screen = true := by
  suffices h : (batches.drop 0).all screen = true by simpa only [List.drop_zero] using h
  apply prepend_pass batches 0 c0
  apply prepend_pass batches 1 c1
  apply prepend_pass batches 2 c2
  apply prepend_pass batches 3 c3
  apply prepend_pass batches 4 c4
  apply prepend_pass batches 5 c5
  apply prepend_pass batches 6 c6
  apply prepend_pass batches 7 c7
  apply prepend_pass batches 8 c8
  apply prepend_pass batches 9 c9
  apply prepend_pass batches 10 c10
  apply prepend_pass batches 11 c11
  apply prepend_pass batches 12 c12
  apply prepend_pass batches 13 c13
  apply prepend_pass batches 14 c14
  apply prepend_pass batches 15 c15
  apply prepend_pass batches 16 c16
  apply prepend_pass batches 17 c17
  apply prepend_pass batches 18 c18
  apply prepend_pass batches 19 c19
  apply prepend_pass batches 20 c20
  apply prepend_pass batches 21 c21
  apply prepend_pass batches 22 c22
  apply prepend_pass batches 23 c23
  apply prepend_pass batches 24 c24
  apply prepend_pass batches 25 c25
  apply prepend_pass batches 26 c26
  apply prepend_pass batches 27 c27
  apply prepend_pass batches 28 c28
  apply prepend_pass batches 29 c29
  apply prepend_pass batches 30 c30
  apply prepend_pass batches 31 c31
  apply prepend_pass batches 32 c32
  apply prepend_pass batches 33 c33
  apply prepend_pass batches 34 c34
  apply prepend_pass batches 35 c35
  apply prepend_pass batches 36 c36
  apply prepend_pass batches 37 c37
  apply prepend_pass batches 38 c38
  apply prepend_pass batches 39 c39
  apply prepend_pass batches 40 c40
  apply prepend_pass batches 41 c41
  apply prepend_pass batches 42 c42
  apply prepend_pass batches 43 c43
  apply prepend_pass batches 44 c44
  apply prepend_pass batches 45 c45
  apply prepend_pass batches 46 c46
  apply prepend_pass batches 47 c47
  apply prepend_pass batches 48 c48
  apply prepend_pass batches 49 c49
  apply prepend_pass batches 50 c50
  apply prepend_pass batches 51 c51
  apply prepend_pass batches 52 c52
  apply prepend_pass batches 53 c53
  apply prepend_pass batches 54 c54
  apply prepend_pass batches 55 c55
  apply prepend_pass batches 56 c56
  apply prepend_pass batches 57 c57
  apply prepend_pass batches 58 c58
  apply prepend_pass batches 59 c59
  apply prepend_pass batches 60 c60
  apply prepend_pass batches 61 c61
  apply prepend_pass batches 62 c62
  apply prepend_pass batches 63 c63
  apply prepend_pass batches 64 c64
  apply prepend_pass batches 65 c65
  apply prepend_pass batches 66 c66
  apply prepend_pass batches 67 c67
  apply prepend_pass batches 68 c68
  apply prepend_pass batches 69 c69
  apply prepend_pass batches 70 c70
  apply prepend_pass batches 71 c71
  apply prepend_pass batches 72 c72
  apply prepend_pass batches 73 c73
  apply prepend_pass batches 74 c74
  apply prepend_pass batches 75 c75
  apply prepend_pass batches 76 c76
  apply prepend_pass batches 77 c77
  apply prepend_pass batches 78 c78
  apply prepend_pass batches 79 c79
  apply prepend_pass batches 80 c80
  apply prepend_pass batches 81 c81
  apply prepend_pass batches 82 c82
  apply prepend_pass batches 83 c83
  apply prepend_pass batches 84 c84
  apply prepend_pass batches 85 c85
  apply prepend_pass batches 86 c86
  apply prepend_pass batches 87 c87
  apply prepend_pass batches 88 c88
  apply prepend_pass batches 89 c89
  apply prepend_pass batches 90 c90
  apply prepend_pass batches 91 c91
  apply prepend_pass batches 92 c92
  apply prepend_pass batches 93 c93
  apply prepend_pass batches 94 c94
  apply prepend_pass batches 95 c95
  rw [List.drop_eq_nil_of_le hlen]
  rfl

theorem checked : batches.all screen = true :=
  concat batches (by decide +kernel)
    pass0 pass1 pass2 pass3 pass4 pass5 pass6 pass7
    pass8 pass9 pass10 pass11 pass12 pass13 pass14 pass15
    pass16 pass17 pass18 pass19 pass20 pass21 pass22 pass23
    pass24 pass25 pass26 pass27 pass28 pass29 pass30 pass31
    pass32 pass33 pass34 pass35 pass36 pass37 pass38 pass39
    pass40 pass41 pass42 pass43 pass44 pass45 pass46 pass47
    pass48 pass49 pass50 pass51 pass52 pass53 pass54 pass55
    pass56 pass57 pass58 pass59 pass60 pass61 pass62 pass63
    pass64 pass65 pass66 pass67 pass68 pass69 pass70 pass71
    pass72 pass73 pass74 pass75 pass76 pass77 pass78 pass79
    pass80 pass81 pass82 pass83 pass84 pass85 pass86 pass87
    pass88 pass89 pass90 pass91 pass92 pass93 pass94 pass95

private theorem abstract_test
    (f : List Nat → Int → List Int → List Nat → List Int → Bool)
    (g : List Int → List (List Nat × List Int))
    {bs : List Batch}
    (ch : bs.all (fun a => (g a.1).all fun p =>
      a.2.all fun b => f b.1 b.2 a.1 p.1 p.2) = true)
    {zs ws : List Nat} {hs us : List Int} {h : Int}
    (mem : (zs,h,hs) ∈ bs.flatMap expand) (opt : (ws,us) ∈ g hs) :
    f zs h hs ws us = true := by
  obtain ⟨⟨ds,items⟩,hd,hb⟩ := List.mem_flatMap.mp mem
  unfold expand at hb
  obtain ⟨⟨ys,k⟩,hh,e⟩ := List.mem_map.mp hb
  change (ys,k,ds) = (zs,h,hs) at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  have r := List.all_eq_true.mp ch _ hd
  exact List.all_eq_true.mp (List.all_eq_true.mp r _ opt) _ hh

theorem Config.impossible {Z W R T H J : List Int} {h q : Int}
    (c : Config Z W R T H J h q) : False := by
  obtain ⟨zs,hs,m,pz,ph⟩ := c.initial
  obtain ⟨ws,us,mo,pw,sub⟩ := c.extreme ph
  have mem : (zs,h,hs) ∈ batches.flatMap expand :=
    (congrArg (fun l => (zs,h,hs) ∈ l) expand_batches).mpr m
  exact c.done pz ph pw sub (abstract_test test opts (bs := batches) checked mem mo)

theorem Pair.impossible {qs : List Cell} {j : Nat} {a b : Int}
    (h : Pair qs j a b) (ok : Legal 75 qs) : False := by
  obtain ⟨Z,W,R,T,H,J,g⟩ := h.grid ok
  obtain ⟨_,_,c⟩ := g.reduce
  exact c.impossible

end Queen75.Forty
