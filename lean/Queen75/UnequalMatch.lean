import Queen75.UnequalMatch0
import Queen75.UnequalMatch1
import Queen75.UnequalMatch2
import Queen75.UnequalMatch3
import Queen75.UnequalMatch4
import Queen75.UnequalMatch5
import Queen75.UnequalMatch6
import Queen75.UnequalMatch7
import Queen75.UnequalMatch8
import Queen75.UnequalMatch9
import Queen75.UnequalMatch10
import Queen75.UnequalMatch11
import Queen75.UnequalMatch12
import Queen75.UnequalMatch13
import Queen75.UnequalMatch14
import Queen75.UnequalMatch15

/-!
# IV.3. Reducing 752 ordered pairs to 27 by matching

The files in this family contain explicit points and kernel computations
for consecutive sublists. The final step covers the entire tail.
-/
namespace Queen75.Unequal
open Matching

theorem matched {x y d s : List Int} (h : (x,y) ∈ pairs) (c : ZI.Cover x y d s)
    (bud : d.length+s.length ≤ 20) : (x,y) ∈ survivors := by
  suffices ok : Good pairs from ok h c bud
  apply join _ 48 batch0
  apply join _ 48 batch1
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch2
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch3
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch4
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch5
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch6
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch7
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch8
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch9
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch10
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch11
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch12
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch13
  simp only [List.drop_drop, Nat.reduceAdd]
  apply join _ 48 batch14
  simp only [List.drop_drop, Nat.reduceAdd]
  exact batch15

end Queen75.Unequal
