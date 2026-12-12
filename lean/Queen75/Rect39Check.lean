import Std

/-!
# A finite scalar obstruction

Once the step and the discrepancy are fixed, the aligned model
fixes A up to two choices. The row offset t determines U and V,
and the sum of the repeated columns leaves at most two values of a.
The remaining test is whether the squared difference of the repeated
columns is a square compatible with their sum. No board, placement,
axis set or diagonal list is enumerated.
-/
namespace Queen75.Rect39

def delta (A C d a t : Int) : Int :=
  let v := C - 75*t
  let u := A - C - v
  2*(37*A*A + 39*C*C - 342*d*d + u*u + v*v - 70300 - 75*(a*a+t*t)) -
    (75*a+A+u)*(75*a+A+u)

def reject (A C d a t : Int) : Bool :=
  let s := 77*a+2*(A-C)+75*t
  let v := delta A C d a t
  decide (s < -74 ∨ 74 < s ∨ v < 0 ∨ (74+s)*(74+s) < v ∨ (74-s)*(74-s) < v) ||
    (List.range 75).all (fun n : Nat => decide (v ≠ (n:Int)*n))

def offsets (A C d t : Int) : Bool :=
  let z := (-(2*(A-C)+75*t))/77
  reject A C d z t && reject A C d (z+1) t

def stepTest (d : Int) (i : Nat) : Bool :=
  let c := (i:Int)-37
  (List.range 9).all fun j : Nat =>
    let t := (j:Int)-4
    offsets (19*d+c) c d t && offsets (19*d-c) c d t

def level (d : Int) : Bool := (List.range 75).all (stepTest d)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false

private def piece (d : Int) (i : Nat) :=
  (((List.range 75).drop i).take 5).all (stepTest d)

private theorem prepend (d : Int) (i : Nat) (a : piece d i = true)
    (b : ((List.range 75).drop (i+5)).all (stepTest d) = true) :
    ((List.range 75).drop i).all (stepTest d) = true := by
  have h := congrArg (fun l => l.all (stepTest d)) (List.take_append_drop 5 ((List.range 75).drop i))
  unfold piece at a
  simp only [List.all_append,List.drop_drop,a,b,Bool.and_self] at h
  exact h.symm

private theorem pass1_0 : piece 1 0 = true := by decide +kernel
private theorem pass1_5 : piece 1 5 = true := by decide +kernel
private theorem pass1_10 : piece 1 10 = true := by decide +kernel
private theorem pass1_15 : piece 1 15 = true := by decide +kernel
private theorem pass1_20 : piece 1 20 = true := by decide +kernel
private theorem pass1_25 : piece 1 25 = true := by decide +kernel
private theorem pass1_30 : piece 1 30 = true := by decide +kernel
private theorem pass1_35 : piece 1 35 = true := by decide +kernel
private theorem pass1_40 : piece 1 40 = true := by decide +kernel
private theorem pass1_45 : piece 1 45 = true := by decide +kernel
private theorem pass1_50 : piece 1 50 = true := by decide +kernel
private theorem pass1_55 : piece 1 55 = true := by decide +kernel
private theorem pass1_60 : piece 1 60 = true := by decide +kernel
private theorem pass1_65 : piece 1 65 = true := by decide +kernel
private theorem pass1_70 : piece 1 70 = true := by decide +kernel

theorem check1 : level 1 = true := by
  unfold level
  rw [← List.drop_zero (l:=List.range 75)]
  apply prepend 1 0 pass1_0
  apply prepend 1 5 pass1_5
  apply prepend 1 10 pass1_10
  apply prepend 1 15 pass1_15
  apply prepend 1 20 pass1_20
  apply prepend 1 25 pass1_25
  apply prepend 1 30 pass1_30
  apply prepend 1 35 pass1_35
  apply prepend 1 40 pass1_40
  apply prepend 1 45 pass1_45
  apply prepend 1 50 pass1_50
  apply prepend 1 55 pass1_55
  apply prepend 1 60 pass1_60
  apply prepend 1 65 pass1_65
  apply prepend 1 70 pass1_70
  rw [List.drop_eq_nil_of_le (show (List.range 75).length ≤ 70+5 by decide)]
  rfl

private theorem pass2_0 : piece 2 0 = true := by decide +kernel
private theorem pass2_5 : piece 2 5 = true := by decide +kernel
private theorem pass2_10 : piece 2 10 = true := by decide +kernel
private theorem pass2_15 : piece 2 15 = true := by decide +kernel
private theorem pass2_20 : piece 2 20 = true := by decide +kernel
private theorem pass2_25 : piece 2 25 = true := by decide +kernel
private theorem pass2_30 : piece 2 30 = true := by decide +kernel
private theorem pass2_35 : piece 2 35 = true := by decide +kernel
private theorem pass2_40 : piece 2 40 = true := by decide +kernel
private theorem pass2_45 : piece 2 45 = true := by decide +kernel
private theorem pass2_50 : piece 2 50 = true := by decide +kernel
private theorem pass2_55 : piece 2 55 = true := by decide +kernel
private theorem pass2_60 : piece 2 60 = true := by decide +kernel
private theorem pass2_65 : piece 2 65 = true := by decide +kernel
private theorem pass2_70 : piece 2 70 = true := by decide +kernel

theorem check2 : level 2 = true := by
  unfold level
  rw [← List.drop_zero (l:=List.range 75)]
  apply prepend 2 0 pass2_0
  apply prepend 2 5 pass2_5
  apply prepend 2 10 pass2_10
  apply prepend 2 15 pass2_15
  apply prepend 2 20 pass2_20
  apply prepend 2 25 pass2_25
  apply prepend 2 30 pass2_30
  apply prepend 2 35 pass2_35
  apply prepend 2 40 pass2_40
  apply prepend 2 45 pass2_45
  apply prepend 2 50 pass2_50
  apply prepend 2 55 pass2_55
  apply prepend 2 60 pass2_60
  apply prepend 2 65 pass2_65
  apply prepend 2 70 pass2_70
  rw [List.drop_eq_nil_of_le (show (List.range 75).length ≤ 70+5 by decide)]
  rfl

private theorem pass3_0 : piece 3 0 = true := by decide +kernel
private theorem pass3_5 : piece 3 5 = true := by decide +kernel
private theorem pass3_10 : piece 3 10 = true := by decide +kernel
private theorem pass3_15 : piece 3 15 = true := by decide +kernel
private theorem pass3_20 : piece 3 20 = true := by decide +kernel
private theorem pass3_25 : piece 3 25 = true := by decide +kernel
private theorem pass3_30 : piece 3 30 = true := by decide +kernel
private theorem pass3_35 : piece 3 35 = true := by decide +kernel
private theorem pass3_40 : piece 3 40 = true := by decide +kernel
private theorem pass3_45 : piece 3 45 = true := by decide +kernel
private theorem pass3_50 : piece 3 50 = true := by decide +kernel
private theorem pass3_55 : piece 3 55 = true := by decide +kernel
private theorem pass3_60 : piece 3 60 = true := by decide +kernel
private theorem pass3_65 : piece 3 65 = true := by decide +kernel
private theorem pass3_70 : piece 3 70 = true := by decide +kernel

theorem check3 : level 3 = true := by
  unfold level
  rw [← List.drop_zero (l:=List.range 75)]
  apply prepend 3 0 pass3_0
  apply prepend 3 5 pass3_5
  apply prepend 3 10 pass3_10
  apply prepend 3 15 pass3_15
  apply prepend 3 20 pass3_20
  apply prepend 3 25 pass3_25
  apply prepend 3 30 pass3_30
  apply prepend 3 35 pass3_35
  apply prepend 3 40 pass3_40
  apply prepend 3 45 pass3_45
  apply prepend 3 50 pass3_50
  apply prepend 3 55 pass3_55
  apply prepend 3 60 pass3_60
  apply prepend 3 65 pass3_65
  apply prepend 3 70 pass3_70
  rw [List.drop_eq_nil_of_le (show (List.range 75).length ≤ 70+5 by decide)]
  rfl

private theorem pass4_0 : piece 4 0 = true := by decide +kernel
private theorem pass4_5 : piece 4 5 = true := by decide +kernel
private theorem pass4_10 : piece 4 10 = true := by decide +kernel
private theorem pass4_15 : piece 4 15 = true := by decide +kernel
private theorem pass4_20 : piece 4 20 = true := by decide +kernel
private theorem pass4_25 : piece 4 25 = true := by decide +kernel
private theorem pass4_30 : piece 4 30 = true := by decide +kernel
private theorem pass4_35 : piece 4 35 = true := by decide +kernel
private theorem pass4_40 : piece 4 40 = true := by decide +kernel
private theorem pass4_45 : piece 4 45 = true := by decide +kernel
private theorem pass4_50 : piece 4 50 = true := by decide +kernel
private theorem pass4_55 : piece 4 55 = true := by decide +kernel
private theorem pass4_60 : piece 4 60 = true := by decide +kernel
private theorem pass4_65 : piece 4 65 = true := by decide +kernel
private theorem pass4_70 : piece 4 70 = true := by decide +kernel

theorem check4 : level 4 = true := by
  unfold level
  rw [← List.drop_zero (l:=List.range 75)]
  apply prepend 4 0 pass4_0
  apply prepend 4 5 pass4_5
  apply prepend 4 10 pass4_10
  apply prepend 4 15 pass4_15
  apply prepend 4 20 pass4_20
  apply prepend 4 25 pass4_25
  apply prepend 4 30 pass4_30
  apply prepend 4 35 pass4_35
  apply prepend 4 40 pass4_40
  apply prepend 4 45 pass4_45
  apply prepend 4 50 pass4_50
  apply prepend 4 55 pass4_55
  apply prepend 4 60 pass4_60
  apply prepend 4 65 pass4_65
  apply prepend 4 70 pass4_70
  rw [List.drop_eq_nil_of_le (show (List.range 75).length ≤ 70+5 by decide)]
  rfl

end Queen75.Rect39
