import Queen75.ThirdMRows

/-! # Individual interpolation equations for one 10 by 9 rectangle -/
namespace Queen75.Unequal
open Queen75.Third.M108 Queen75.ZI Queen75.Unpaired
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
set_option Elab.async false

structure Single (x y d s : List Int) : Prop where
  nx : x.Nodup
  ny : y.Nodup
  lx : x.length = 10
  ly : y.length = 9
  ld : d.length = 10
  ls : s.length = 8
  first : Cover x y d s

variable {x y d s : List Int}

theorem Single.eqp19 (w : Single x y d s) : p19 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=9) (r:=1) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_7_9,k9_8_9,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p19,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp28 (w : Single x y d s) : p28 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=8) (r:=2) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_7_8,k10_7_9,k10_6_8,k9_8_8,k9_8_9,k9_7_8,k8_8_8,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p28,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp29 (w : Single x y d s) : p29 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=9) (r:=2) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_7_9,k10_7_10,k10_6_9,k9_8_9,k9_8_10,k9_7_9,k8_8_9,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p29,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp37 (w : Single x y d s) : p37 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=7) (r:=3) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 2 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_7_7,k10_7_8,k10_7_9,k10_6_7,k10_6_8,k10_5_7,k9_8_7,k9_8_8,k9_8_9,k9_7_7,k9_7_8,k9_6_7,k8_8_7,k8_8_8,k8_7_7,k7_8_7,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p37,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp38 (w : Single x y d s) : p38 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=8) (r:=3) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_7_8,k10_7_9,k10_7_10,k10_6_8,k10_6_9,k10_5_8,k9_8_8,k9_8_9,k9_8_10,k9_7_8,k9_7_9,k9_6_8,k8_8_8,k8_8_9,k8_7_8,k7_8_8,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p38,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp39 (w : Single x y d s) : p39 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=9) (r:=3) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 2
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_7_9,k10_7_10,k10_7_11,k10_6_9,k10_6_10,k10_5_9,k9_8_9,k9_8_10,k9_8_11,k9_7_9,k9_7_10,k9_6_9,k8_8_9,k8_8_10,k8_7_9,k7_8_9,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p39,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp46 (w : Single x y d s) : p46 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=6) (r:=4) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 3 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_6,k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_7_6,k10_7_7,k10_7_8,k10_7_9,k10_6_6,k10_6_7,k10_6_8,k10_5_6,k10_5_7,k10_4_6,k9_8_6,k9_8_7,k9_8_8,k9_8_9,k9_7_6,k9_7_7,k9_7_8,k9_6_6,k9_6_7,k9_5_6,k8_8_6,k8_8_7,k8_8_8,k8_7_6,k8_7_7,k8_6_6,k7_8_6,k7_8_7,k7_7_6,k6_8_6,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p46,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp47 (w : Single x y d s) : p47 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=7) (r:=4) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 2 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_7_7,k10_7_8,k10_7_9,k10_7_10,k10_6_7,k10_6_8,k10_6_9,k10_5_7,k10_5_8,k10_4_7,k9_8_7,k9_8_8,k9_8_9,k9_8_10,k9_7_7,k9_7_8,k9_7_9,k9_6_7,k9_6_8,k9_5_7,k8_8_7,k8_8_8,k8_8_9,k8_7_7,k8_7_8,k8_6_7,k7_8_7,k7_8_8,k7_7_7,k6_8_7,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p47,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp48 (w : Single x y d s) : p48 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=8) (r:=4) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 2
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_7_8,k10_7_9,k10_7_10,k10_7_11,k10_6_8,k10_6_9,k10_6_10,k10_5_8,k10_5_9,k10_4_8,k9_8_8,k9_8_9,k9_8_10,k9_8_11,k9_7_8,k9_7_9,k9_7_10,k9_6_8,k9_6_9,k9_5_8,k8_8_8,k8_8_9,k8_8_10,k8_7_8,k8_7_9,k8_6_8,k7_8_8,k7_8_9,k7_7_8,k6_8_8,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p48,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem Single.eqp49 (w : Single x y d s) : p49 (data x y [] d s) = 0 := by
  have lx := w.lx
  have ly := w.ly
  have h := TwoW_zero (k:=9) (r:=4) w.nx w.ny w.first
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 3
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_8_13,k10_7_9,k10_7_10,k10_7_11,k10_7_12,k10_6_9,k10_6_10,k10_6_11,k10_5_9,k10_5_10,k10_4_9,k9_8_9,k9_8_10,k9_8_11,k9_8_12,k9_7_9,k9_7_10,k9_7_11,k9_6_9,k9_6_10,k9_5_9,k8_8_9,k8_8_10,k8_8_11,k8_7_9,k8_7_10,k8_6_9,k7_8_9,k7_8_10,k7_7_9,k6_8_9,E_zero,H_zero,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [p49,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

end Queen75.Unequal
