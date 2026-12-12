import Queen75.ThirdMData
import Queen75.ThirdLoose

namespace Queen75.Third.M108
open Queen75.ZI Queen75.Unpaired
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
set_option Elab.async false
variable {x y t d s : List Int}

theorem k10_8_9 : coeff 10 8 9 = -140 := by decide +kernel
theorem k10_8_10 : coeff 10 8 10 = 14 := by decide +kernel
theorem k10_7_9 : coeff 10 7 9 = -70 := by decide +kernel
theorem k9_8_9 : coeff 9 8 9 = -70 := by decide +kernel

theorem eqp19 (w : Pair108 x y t d s) : p19 (data x y t d s) = 0 := by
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

theorem eqq19 (w : Pair108 x y t d s) : q19 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=9) (r:=1) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_7_9,k9_8_9,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q19,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_8 : coeff 10 8 8 = 14 := by decide +kernel
theorem k10_7_8 : coeff 10 7 8 = -70 := by decide +kernel
theorem k10_6_8 : coeff 10 6 8 = -90 := by decide +kernel
theorem k9_8_8 : coeff 9 8 8 = 70 := by decide +kernel
theorem k9_7_8 : coeff 9 7 8 = 0 := by decide +kernel
theorem k8_8_8 : coeff 8 8 8 = 70 := by decide +kernel

theorem eqp28 (w : Pair108 x y t d s) : p28 (data x y t d s) = 0 := by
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

theorem eqq28 (w : Pair108 x y t d s) : q28 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=8) (r:=2) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_7_8,k10_7_9,k10_6_8,k9_8_8,k9_8_9,k9_7_8,k8_8_8,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q28,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_11 : coeff 10 8 11 = 112 := by decide +kernel
theorem k10_7_10 : coeff 10 7 10 = 84 := by decide +kernel
theorem k10_6_9 : coeff 10 6 9 = 20 := by decide +kernel
theorem k9_8_10 : coeff 9 8 10 = -56 := by decide +kernel
theorem k9_7_9 : coeff 9 7 9 = -70 := by decide +kernel
theorem k8_8_9 : coeff 8 8 9 = 0 := by decide +kernel

theorem eqp29 (w : Pair108 x y t d s) : p29 (data x y t d s) = 0 := by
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

theorem eqq29 (w : Pair108 x y t d s) : q29 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=9) (r:=2) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_7_9,k10_7_10,k10_6_9,k9_8_9,k9_8_10,k9_7_9,k8_8_9,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q29,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_7 : coeff 10 8 7 = 112 := by decide +kernel
theorem k10_7_7 : coeff 10 7 7 = 84 := by decide +kernel
theorem k10_6_7 : coeff 10 6 7 = 20 := by decide +kernel
theorem k10_5_7 : coeff 10 5 7 = -45 := by decide +kernel
theorem k9_8_7 : coeff 9 8 7 = 56 := by decide +kernel
theorem k9_7_7 : coeff 9 7 7 = 70 := by decide +kernel
theorem k9_6_7 : coeff 9 6 7 = 45 := by decide +kernel
theorem k8_8_7 : coeff 8 8 7 = 0 := by decide +kernel
theorem k8_7_7 : coeff 8 7 7 = 35 := by decide +kernel
theorem k7_8_7 : coeff 7 8 7 = -35 := by decide +kernel

theorem eqp37 (w : Pair108 x y t d s) : p37 (data x y t d s) = 0 := by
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

theorem eqq37 (w : Pair108 x y t d s) : q37 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=7) (r:=3) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 2 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_7_7,k10_7_8,k10_7_9,k10_6_7,k10_6_8,k10_5_7,k9_8_7,k9_8_8,k9_8_9,k9_7_7,k9_7_8,k9_6_7,k8_8_7,k8_8_8,k8_7_7,k7_8_7,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q37,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_5_8 : coeff 10 5 8 = -45 := by decide +kernel
theorem k9_6_8 : coeff 9 6 8 = -45 := by decide +kernel
theorem k8_7_8 : coeff 8 7 8 = 35 := by decide +kernel
theorem k7_8_8 : coeff 7 8 8 = 35 := by decide +kernel

theorem eqp38 (w : Pair108 x y t d s) : p38 (data x y t d s) = 0 := by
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

theorem eqq38 (w : Pair108 x y t d s) : q38 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=8) (r:=3) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_7_8,k10_7_9,k10_7_10,k10_6_8,k10_6_9,k10_5_8,k9_8_8,k9_8_9,k9_8_10,k9_7_8,k9_7_9,k9_6_8,k8_8_8,k8_8_9,k8_7_8,k7_8_8,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q38,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_12 : coeff 10 8 12 = -28 := by decide +kernel
theorem k10_7_11 : coeff 10 7 11 = 28 := by decide +kernel
theorem k10_6_10 : coeff 10 6 10 = 64 := by decide +kernel
theorem k10_5_9 : coeff 10 5 9 = 65 := by decide +kernel
theorem k9_8_11 : coeff 9 8 11 = 56 := by decide +kernel
theorem k9_7_10 : coeff 9 7 10 = 14 := by decide +kernel
theorem k9_6_9 : coeff 9 6 9 = -25 := by decide +kernel
theorem k8_8_10 : coeff 8 8 10 = -56 := by decide +kernel
theorem k8_7_9 : coeff 8 7 9 = -35 := by decide +kernel
theorem k7_8_9 : coeff 7 8 9 = 35 := by decide +kernel

theorem eqp39 (w : Pair108 x y t d s) : p39 (data x y t d s) = 0 := by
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

theorem eqq39 (w : Pair108 x y t d s) : q39 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=9) (r:=3) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 2
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_7_9,k10_7_10,k10_7_11,k10_6_9,k10_6_10,k10_5_9,k9_8_9,k9_8_10,k9_8_11,k9_7_9,k9_7_10,k9_6_9,k8_8_9,k8_8_10,k8_7_9,k7_8_9,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q39,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_6 : coeff 10 8 6 = -28 := by decide +kernel
theorem k10_7_6 : coeff 10 7 6 = 28 := by decide +kernel
theorem k10_6_6 : coeff 10 6 6 = 64 := by decide +kernel
theorem k10_5_6 : coeff 10 5 6 = 65 := by decide +kernel
theorem k10_4_6 : coeff 10 4 6 = 27 := by decide +kernel
theorem k9_8_6 : coeff 9 8 6 = -56 := by decide +kernel
theorem k9_7_6 : coeff 9 7 6 = -14 := by decide +kernel
theorem k9_6_6 : coeff 9 6 6 = 25 := by decide +kernel
theorem k9_5_6 : coeff 9 5 6 = 45 := by decide +kernel
theorem k8_8_6 : coeff 8 8 6 = -56 := by decide +kernel
theorem k8_7_6 : coeff 8 7 6 = -35 := by decide +kernel
theorem k8_6_6 : coeff 8 6 6 = -5 := by decide +kernel
theorem k7_8_6 : coeff 7 8 6 = -35 := by decide +kernel
theorem k7_7_6 : coeff 7 7 6 = -35 := by decide +kernel
theorem k6_8_6 : coeff 6 8 6 = -5 := by decide +kernel

theorem eqp46 (w : Pair108 x y t d s) : p46 (data x y t d s) = 0 := by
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

theorem eqq46 (w : Pair108 x y t d s) : q46 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=6) (r:=4) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 3 0
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_6,k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_7_6,k10_7_7,k10_7_8,k10_7_9,k10_6_6,k10_6_7,k10_6_8,k10_5_6,k10_5_7,k10_4_6,k9_8_6,k9_8_7,k9_8_8,k9_8_9,k9_7_6,k9_7_7,k9_7_8,k9_6_6,k9_6_7,k9_5_6,k8_8_6,k8_8_7,k8_8_8,k8_7_6,k8_7_7,k8_6_6,k7_8_6,k7_8_7,k7_7_6,k6_8_6,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q46,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_4_7 : coeff 10 4 7 = -72 := by decide +kernel
theorem k9_5_7 : coeff 9 5 7 = 0 := by decide +kernel
theorem k8_6_7 : coeff 8 6 7 = 40 := by decide +kernel
theorem k7_7_7 : coeff 7 7 7 = 0 := by decide +kernel
theorem k6_8_7 : coeff 6 8 7 = -40 := by decide +kernel

theorem eqp47 (w : Pair108 x y t d s) : p47 (data x y t d s) = 0 := by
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

theorem eqq47 (w : Pair108 x y t d s) : q47 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=7) (r:=4) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 2 1
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_7,k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_7_7,k10_7_8,k10_7_9,k10_7_10,k10_6_7,k10_6_8,k10_6_9,k10_5_7,k10_5_8,k10_4_7,k9_8_7,k9_8_8,k9_8_9,k9_8_10,k9_7_7,k9_7_8,k9_7_9,k9_6_7,k9_6_8,k9_5_7,k8_8_7,k8_8_8,k8_8_9,k8_7_7,k8_7_8,k8_6_7,k7_8_7,k7_8_8,k7_7_7,k6_8_7,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q47,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_4_8 : coeff 10 4 8 = 27 := by decide +kernel
theorem k9_5_8 : coeff 9 5 8 = -45 := by decide +kernel
theorem k8_6_8 : coeff 8 6 8 = -5 := by decide +kernel
theorem k7_7_8 : coeff 7 7 8 = 35 := by decide +kernel
theorem k6_8_8 : coeff 6 8 8 = -5 := by decide +kernel

theorem eqp48 (w : Pair108 x y t d s) : p48 (data x y t d s) = 0 := by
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

theorem eqq48 (w : Pair108 x y t d s) : q48 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=8) (r:=4) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 1 2
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_8,k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_7_8,k10_7_9,k10_7_10,k10_7_11,k10_6_8,k10_6_9,k10_6_10,k10_5_8,k10_5_9,k10_4_8,k9_8_8,k9_8_9,k9_8_10,k9_8_11,k9_7_8,k9_7_9,k9_7_10,k9_6_8,k9_6_9,k9_5_8,k8_8_8,k8_8_9,k8_8_10,k8_7_8,k8_7_9,k8_6_8,k7_8_8,k7_8_9,k7_7_8,k6_8_8,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q48,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring
theorem k10_8_13 : coeff 10 8 13 = -56 := by decide +kernel
theorem k10_7_12 : coeff 10 7 12 = -56 := by decide +kernel
theorem k10_6_11 : coeff 10 6 11 = -36 := by decide +kernel
theorem k10_5_10 : coeff 10 5 10 = -1 := by decide +kernel
theorem k10_4_9 : coeff 10 4 9 = 38 := by decide +kernel
theorem k9_8_12 : coeff 9 8 12 = 28 := by decide +kernel
theorem k9_7_11 : coeff 9 7 11 = 42 := by decide +kernel
theorem k9_6_10 : coeff 9 6 10 = 39 := by decide +kernel
theorem k9_5_9 : coeff 9 5 9 = 20 := by decide +kernel
theorem k8_8_11 : coeff 8 8 11 = 0 := by decide +kernel
theorem k8_7_10 : coeff 8 7 10 = -21 := by decide +kernel
theorem k8_6_9 : coeff 8 6 9 = -30 := by decide +kernel
theorem k7_8_10 : coeff 7 8 10 = -21 := by decide +kernel
theorem k7_7_9 : coeff 7 7 9 = 0 := by decide +kernel
theorem k6_8_9 : coeff 6 8 9 = 30 := by decide +kernel

theorem eqp49 (w : Pair108 x y t d s) : p49 (data x y t d s) = 0 := by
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

theorem eqq49 (w : Pair108 x y t d s) : q49 (data x y t d s) = 0 := by
  have nx : (x.map Neg.neg).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply w.nx.imp
    intro a b h
    change -a ≠ -b
    omega
  have lx := w.lx
  have ly := w.lt
  have h := TwoW_zero (k:=9) (r:=4) nx w.nt w.second
    (by simp [lx]) (by omega) (by decide) w.ld w.ls (by decide) 0 3
    (by simp [lx,ly]) (by simp [lx])
  simp only [TwoW,List.range_succ,List.range_zero,List.map_append,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,
    Nat.reduceSub,Nat.reduceAdd,Int.reduceAdd,
    (show ((0:Nat):Int)=0 by rfl),(show ((1:Nat):Int)=1 by rfl),(show ((2:Nat):Int)=2 by rfl),(show ((3:Nat):Int)=3 by rfl),(show ((4:Nat):Int)=4 by rfl),
    Int.add_zero,Int.zero_add] at h
  simp only [k10_8_9,k10_8_10,k10_8_11,k10_8_12,k10_8_13,k10_7_9,k10_7_10,k10_7_11,k10_7_12,k10_6_9,k10_6_10,k10_6_11,k10_5_9,k10_5_10,k10_4_9,k9_8_9,k9_8_10,k9_8_11,k9_8_12,k9_7_9,k9_7_10,k9_7_11,k9_6_9,k9_6_10,k9_5_9,k8_8_9,k8_8_10,k8_8_11,k8_7_9,k8_7_10,k8_6_9,k7_8_9,k7_8_10,k7_7_9,k6_8_9,E_zero,H_zero,negH,
    Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at h
  simp only [q49,data]
  apply Int.eq_of_mul_eq_mul_left (show (331776:Int) ≠ 0 by decide)
  rw [Int.mul_zero, ← h]
  int_ring

theorem equations (w : Pair108 x y t d s) : Equations (data x y t d s) :=
  ⟨eqp19 w, eqq19 w, eqp28 w, eqq28 w, eqp29 w, eqq29 w, eqp37 w, eqq37 w, eqp38 w, eqq38 w, eqp39 w, eqq39 w, eqp46 w, eqq46 w, eqp47 w, eqq47 w, eqp48 w, eqq48 w, eqp49 w, eqq49 w⟩
end Queen75.Third.M108
