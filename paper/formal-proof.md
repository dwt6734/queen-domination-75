# Formal verification and reproducibility

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-verify"></a>

## 9.1 The assertion checked

The file [`Queen75/Problem.lean`](../lean/Queen75/Problem.lean) proves the following statement with no project-defined predicates in its type. The only argument is the number of indices.

```lean
theorem queen_domination_75 (k : Nat) :
    (∃ f : Fin k → Fin 75 × Fin 75, ∀ a b : Fin 75, ∃ i : Fin k,
      (f i).1 = a ∨ (f i).2 = b ∨
      ((f i).1.val - (a.val : Int)).natAbs = ((f i).2.val - (b.val : Int)).natAbs) ↔
      39 ≤ k
```

The subtractions take place in $\mathbb{Z}$. In the underlying list model, [`Board.lean`](../lean/Queen75/Board.lean) uses natural coordinates and rewrites the two diagonal equalities using addition. A legal list has no repeated square and lies in the board. Theorem [`Standard.attacks_iff`](../lean/Queen75/Standard.lean) identifies the two attack relations. The transformations [`Standard.to_cover`](../lean/Queen75/Standard.lean) and [`Standard.from_cover`](../lean/Queen75/Standard.lean) take supports and index lists, respectively.

The supplementary file [`Distinct.lean`](../lean/Distinct.lean) proves the injective formulation in Theorem [1.1](introduction.md#thm-main). It enumerates the board by quotient and remainder upon division by $75$ to prove the cardinality bound and the existence of a fresh square at each extension step. The file [`BoardCheck.lean`](../lean/BoardCheck.lean) proves the version with coordinates $1,\dots,75$ using only addition and equality for each diagonal. Both corollaries use the main proof.

## 9.2 Proof dependencies

Table [3](#tab-proof) lists entry points in namespace `Queen75`. The theorem [`no38_of_checks`](../lean/Queen75/Finish.lean) has three families of finite inequalities as hypotheses. Its application in [`Exact.lean`](../lean/Queen75/Exact.lean) supplies proofs of all three. The proof of [`exact39`](../lean/Queen75/Exact.lean) combines this unconditional exclusion with [`upper39`](../lean/Queen75/Witness.lean) by [`exact_iff_no38`](../lean/Queen75/Reduction.lean).

<a name="tab-proof"></a>

**Table 3.** Selected declarations in the formal proof.

| Mathematical step | Lean declaration |
| --- | --- |
| Witness and perimeter | [`upper39`](../lean/Queen75/Witness.lean), [`frame_bound`](../lean/Queen75/Frame.lean) |
| Coefficient tests | [`Unpaired.tight_coeff`](../lean/Queen75/Unpaired.lean), [`ZI.TwoW_zero`](../lean/Queen75/TwoWeighted.lean) |
| Colour balance and profiles | [`balanced38`](../lean/Queen75/ColourBalance.lean), [`nine_cases`](../lean/Queen75/NineCases.lean) |
| Two classes of size twenty | [`no_double_twenty`](../lean/Queen75/SixCases.lean) |
| Two excess occurrences | [`Rect39.exclude`](../lean/Queen75/Rect39End.lean), [`Eq19.exclude`](../lean/Queen75/Eq19End.lean) |
| One remaining class of size twenty | [`Third.exclusions`](../lean/Queen75/ThirdMEnd.lean), [`last_two_cases`](../lean/Queen75/TwoCases.lean) |
| Selection and split | [`select_final_grid`](../lean/Queen75/FinalProfiles.lean), [`Four.selected_mod_four`](../lean/Queen75/FourSplit.lean) |
| Equal counts | [`Large.nine`](../lean/Queen75/LargeSquare.lean), [`Large.ten`](../lean/Queen75/LargeSquare.lean) |
| Unequal counts | [`Unequal.strips`](../lean/Queen75/UnequalBounds.lean), [`Unequal.Placed.restricted`](../lean/Queen75/UnequalRestricted.lean) |
| Three completeness theorems | [`FourthLP.complete`](../lean/Queen75/FourthABCComplete.lean), [`FourthLP.Restricted.complete`](../lean/Queen75/UnequalABCComplete.lean), [`OddLP.complete`](../lean/Queen75/OddComplete.lean) |
| Conclusion | [`no38`](../lean/Queen75/Exact.lean), [`exact39`](../lean/Queen75/Exact.lean), [`Standard.every_38_misses`](../lean/Queen75/Exact.lean) |

## 9.3 Rebuilding the proof

Use the Lean 4.19.0 toolchain specified in [`lean-toolchain`](../lean/lean-toolchain). No additional Lean package is needed. From the `lean` directory of the distribution run

```sh
LEAN_NUM_THREADS=2 lake build
lake env lean Check.lean
lake env lean AuditPath.lean
lake env lean Audit.lean
lake env lean Map.lean
lake env lean BoardCheck.lean
lake env lean Distinct.lean
```

A lower thread count reduces peak memory use. The library build includes the integer data. Arithmetic certificates are verified by proof terms checked by the Lean kernel, including reductions of closed Boolean tests. The Lean checker verifies the integer weights independently of the search program that found them.

The dependency traversal in [`AuditPath.lean`](../lean/AuditPath.lean) reaches $18\,102$ project declarations in $516$ modules from `Queen75.exact39`. It checks for the presence of the initial and final profile reductions, the three completeness theorems and the upper bound. The broader pass in [`Audit.lean`](../lean/Audit.lean) starts with all project theorems and other safe declarations in the library, including private names. It covers $20\,278$ declarations in $526$ declaring modules, of which $16\,153$ declarations are theorems. The dependencies on axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. The two supplementary corollaries print their own axiom dependencies separately. The file [`Map.lean`](../lean/Map.lean) also identifies the declaring module of each entry in Table [3](#tab-proof) and tests its membership in the dependency closure of the indexed theorem. For example, [`Standard.every_38_misses`](../lean/Queen75/Exact.lean) is a separate consequence of the lower bound.

## 9.4 Independent arithmetic checks

The supplementary programs under [`lean/tools/`](../lean/tools) permit smaller parts of the calculation to be reproduced without a Lean installation. They are arithmetic cross-checks. In particular the logical step from an arbitrary placement to the input of a finite test is part of the Lean proof. The programs do not establish that step on their own.

| Program | Examples of checks |
| --- | --- |
| [`first_checks.py`](../lean/tools/first_checks.py) | Reflection ranks, 88 squares, 528 deletions, energy bounds |
| [`check_middle.py`](../lean/tools/check_middle.py) | 221 certificates, polynomial ranks and 10,800 scalar trials |
| [`third_audit.py`](../lean/tools/third_audit.py) | 92,378 subsets, 158 certificates and 1,570 pairs of extrema |
| [`four_audit.py`](../lean/tools/four_audit.py) | Residue counts, paired squares and endpoint table |
| [`unequal_checks.py`](../lean/tools/unequal_checks.py) | Moment equations, 57 quadruples and 112 endpoint tests |
| [`fourth_audit.py`](../lean/tools/fourth_audit.py) | 240 common-pair certificates and 957 cases |
| [`recheck.py`](../lean/tools/recheck.py) | The witness and 193 certificates for 5,570 signed triples |

The counts refer to different tests and include no enumeration of placements of $38$ queens. Some programs read the integer data from the source. Others regenerate finite sets directly. The [verification guide](../docs/verification.md) lists the dependencies and commands. The [logs](../logs) give the outputs of the seven tests.

## Scope and provenance

The formal result is the board theorem. The exposition sometimes combines deductions or uses a stronger intermediate lemma in place of two special cases, as indicated in Section [5](twenty-by-nineteen.md#sec-third). The finite proof terms and data are part of the supplementary material. The result concerns ordinary domination. The construction uses two queens in the same column and gives no matching upper bound for independent domination.

Dubiel [6](README.md#ref-6) also reports $\gamma(Q_{75})=39$ using reductions and a SAT computation. The Lean proof here does not rely on that computation.

OpenAI's ChatGPT and Codex were used extensively in developing the mathematical arguments, writing the formal proofs, preparing the arithmetic checks and drafting the manuscript.

[References](README.md#references) · [Detailed instructions for a local build](../docs/verification.md)

---

[← Integer inequalities for the last two profiles](integer-inequalities.md) · [Contents](README.md)
