# The domination number of the 75 × 75 queen graph

**39 queens suffice. Every placement of 38 misses at least one square.**

[Read the paper (PDF)](Queen75.pdf) · [Main theorem in Lean](lean/Queen75/Problem.lean) · [Proof guide](docs/proof-guide.md) · [Reproduce the checks](docs/verification.md) · [한국어 안내](docs/README.ko.md)

A queen covers its own square and every square in its row, column or either diagonal. Queens may attack one another. The minimum number needed to cover the board is $\gamma(Q_{75}) = 39$. The independent domination number is a separate question.

## Why 38 is so close

[Östergård and Weakley (2001, p. 12)](https://doi.org/10.37236/1573) give a placement of 38 queens that covers 5,623 of the 5,625 squares. The two gaps lie in the same row. Adding a queen at $(37,0)$ closes both.

![The 38 queens of Östergård and Weakley leave (16, 0) and (58, 0) uncovered. A queen at (37, 0) covers both.](docs/cover.svg)

The surprising constraint is **colour balance**. All 38 queens in the diagram before the addition stand on squares of the same colour. A hypothetical cover by 38 distinct queens would need [exactly 19 on each colour](lean/Queen75/ColourBalance.lean). Such a cover would have to move at least 19 of the original queens.

The proof starts with the rows and columns containing no queens. Their intersections must be covered diagonally. Perimeter counts and polynomial interpolation reduce the possibilities to [nine profiles](lean/Queen75/NineCases.lean), up to transposition. [Two survive the initial exclusions](lean/Queen75/TwoCases.lean). A further split modulo four and three families of integer inequalities rule out both. The [proof guide](docs/proof-guide.md) connects these steps to the paper and the Lean files.

## What Lean proves

| Question | Statement | Source |
| --- | --- | --- |
| Where do 39 queens go? | An explicit legal placement covers the board. | [`upper39`](lean/Queen75/Witness.lean) |
| Could any 38 work? | Every indexed family of 38 queens misses a square, even with repetitions. | [`Standard.every_38_misses`](lean/Queen75/Exact.lean) |
| When is a cover possible? | With repetitions allowed, exactly when $k \ge 39$. | [`queen_domination_75`](lean/Queen75/Problem.lean) |
| What if the squares must be distinct? | Exactly when $39 \le k \le 5625$. | [`distinct_queens`](lean/Distinct.lean) |

The main theorem uses bounded coordinates and integer differences. Its statement contains no project-specific predicates. The finite inequalities are proved in Lean. The Python calculations provide additional cross-checks.

## Run the verification

Use Python 3.10 or later and Lean 4.19.0 with Lake. The first check needs only Python. The full formal build uses Lean's bundled libraries.

```sh
git clone https://github.com/leejunseo6734/queen-domination-75.git
cd queen-domination-75
python3 verify.py witness
python3 verify.py formal
```

The [verification guide](docs/verification.md) covers installation, direct Lake commands, optional arithmetic checks, expected output and rebuilding the [LaTeX source](paper/main.tex). The [recorded audit](logs/verification.txt) reports only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

## Background and disclosure

[Jason Davies](https://hexagonmath.org/2612.00146v2) reported exact values through order 74 and identified 75 as the next open order in that work. The [bibliography](paper/references.tex) gives the sources for the earlier bounds, construction and methods.

OpenAI's ChatGPT and Codex were used extensively to develop the mathematical arguments, write the Lean proofs and arithmetic checks, and draft the paper. This repository accompanies a preprint. The formal verification covers the mathematical statement in Lean. The exposition and historical claims remain open to review.

Independent builds and mathematical comments are welcome. When reporting a discrepancy, please include the commit, the theorem or paper section, and the command or calculation that exposes it.
