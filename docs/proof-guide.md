# From 38 queens to a contradiction

[Project home](../README.md) · [Paper](../paper/README.md) · [PDF](../Queen75.pdf) · [Verification](verification.md)

The order of the quantifiers is central. For **each** placement of 38 queens there is **some** uncovered square. The square may depend on the placement. Checking the two gaps of one construction alone would give no lower bound.

## 1. Identify the board theorem

The [indexed theorem](../lean/Queen75/Problem.lean) uses a function from $k$ indices to the 75 × 75 board. A square is covered when a queen shares either coordinate with it or the two absolute coordinate differences are equal. Subtraction is over the integers. Repetitions are possible in this formulation.

The [list formulation](../lean/Queen75/Board.lean) requires distinct squares. [Standard.lean](../lean/Queen75/Standard.lean) relates the two formulations. The [injective theorem](../lean/Distinct.lean) also gives the upper endpoint of 5,625 for the number of distinct occupied squares. The [one-based formulation](../lean/BoardCheck.lean) provides a further check on both the coordinates and the diagonal relation. These statements share the same lower-bound proof.

## 2. Check the construction

The [placement](../lean/Queen75/Witness.lean) in §1 has two parts. The list `near` contains the 38 pairs from Östergård and Weakley, translated by $(37,37)$. The theorem `two_missed` identifies exactly $(16,0)$ and $(58,0)$ as the uncovered squares. Both share their row with the extra queen at $(37,0)$. The resulting list is legal and covers every square.

## 3. Follow the lower bound

Suppose 38 distinct queens cover the board. Write $X$ for the vacant columns and $Y$ for the vacant rows. Every cell of $X \times Y$ must be covered by a diagonal. For each colour, the queens supply two lists of labels, one for each diagonal direction. More than one rectangle can depend on the same lists. This sharing is essential when the possible labels on different rectangles are compared.

Separate the vacant columns by parity, then sort their two counts in descending order. Do the same for the rows. These two pairs of counts form a profile. The argument allows transposing the board. The nine profiles are necessary candidates, with no assertion that any is realizable.

| Paper | What to check | Lean entry points |
| --- | --- | --- |
| [§2](../paper/interpolation.md) | Bound the perimeter and extract coefficients from a diagonal cover. | [Frame](../lean/Queen75/Frame.lean), [Unpaired](../lean/Queen75/Unpaired.lean), [TwoWeighted](../lean/Queen75/TwoWeighted.lean) |
| [§3](../paper/nine-profiles.md) | Force 19 queens of each colour and reduce to nine profiles. | [ColourBalance](../lean/Queen75/ColourBalance.lean), [NineCases](../lean/Queen75/NineCases.lean) |
| [§4](../paper/excess-occurrences.md) | Eliminate profiles with a class of size 20 on each axis and cases with two excess occurrences. | [SixCases](../lean/Queen75/SixCases.lean), [Rect39End](../lean/Queen75/Rect39End.lean), [Eq19End](../lean/Queen75/Eq19End.lean) |
| [§5](../paper/twenty-by-nineteen.md) | Exclude the remaining profiles with a 20 by 19 rectangle. | [ThirdMEnd](../lean/Queen75/ThirdMEnd.lean), [TwoCases](../lean/Queen75/TwoCases.lean) |
| [§6](../paper/equal-counts.md) | Select a product, split modulo four and treat the equal counts. | [FinalProfiles](../lean/Queen75/FinalProfiles.lean), [FourSplit](../lean/Queen75/FourSplit.lean), [LargeSquare](../lean/Queen75/LargeSquare.lean) |
| [§7](../paper/unequal-counts.md) | Restrict the axes and labels in the unequal case. | [UnequalBounds](../lean/Queen75/UnequalBounds.lean), [UnequalRestricted](../lean/Queen75/UnequalRestricted.lean) |
| [§8](../paper/integer-inequalities.md) | Check all three families of integer inequalities. | [FourthABCComplete](../lean/Queen75/FourthABCComplete.lean), [UnequalABCComplete](../lean/Queen75/UnequalABCComplete.lean), [OddComplete](../lean/Queen75/OddComplete.lean) |
| [§9](../paper/formal-proof.md) | Assemble the lower bound, then combine it with the construction. | [Finish](../lean/Queen75/Finish.lean), [Exact](../lean/Queen75/Exact.lean), [Problem](../lean/Queen75/Problem.lean) |

After §5 the two remaining profiles, up to transposition, are $((19,19),(19,18))$ and $((19,18),(19,18))$. The subsequent split concerns diagonal counts inside a selected product. This is why the last **two profiles** lead to **three families of checks**.

## 4. Verify that the proof closes

Read the argument in reverse starting at [Exact.lean](../lean/Queen75/Exact.lean). The conditional theorem `no38_of_checks` takes three inputs. At its application all three are supplied by Lean proofs.

```lean
theorem no38 : ¬ HasCover 75 38 :=
  no38_of_checks FourthLP.complete FourthLP.Restricted.complete OddLP.complete

theorem exact39 : IsDominationNumber 75 39 := exact_iff_no38.mpr no38
```

The [reduction](../lean/Queen75/Reduction.lean) uses monotonicity to handle smaller covers. The [dependency check](../lean/AuditPath.lean) verifies that the proof of `exact39` actually uses the three completeness theorems, the profile reductions and the upper bound. The [declaration map](../lean/Map.lean) distinguishes a dependency of the main indexed theorem from a related corollary. For instance, `Standard.every_38_misses` states the obstruction directly and follows separately from the lower bound.

The [recorded run](../logs/verification.txt) and [rebuild instructions](verification.md) make these checks reproducible.
