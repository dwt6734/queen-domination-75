# The domination number of the 75 × 75 queen graph

Junseo Lee · [Zenodo archive, v1.0](https://doi.org/10.5281/zenodo.25116371)

[PDF, 42 pages](../Queen75.pdf) · [LaTeX](main.tex) · [Lean 4](../lean/Queen75/Problem.lean) · [Reproduction guide](../docs/verification.md)

**Abstract.** We determine the domination number of the queen graph on the 75 × 75 board. If 38 queens covered the board, the intersections of their vacant rows and columns would have to be covered by diagonals alone. Splitting the vacant lines by parity gives four rectangles, with opposite rectangles sharing both lists of diagonal labels. Perimeter bounds and polynomial interpolation reduce their dimensions to nine possibilities up to transposition. In the last two cases, a second split modulo four forces the vacant coordinates on two axes to lie in signed arithmetic progressions with one deletion on each axis. Integer inequalities accounting for both deletions and repeated labels exclude the remaining configurations. Together with the construction of Östergård and Weakley this gives $\gamma(Q_{75})=39$. The proof, including the finite checks, is formalized in Lean 4.

### The statement

On the board $`B=\{0,\ldots,74\}^2`$, a set $A\subseteq B$ dominates if for every $(x,y)\in B$ there is a queen $(u,v)\in A$ such that

```math
x=u \;\text{or}\; y=v \;\text{or}\; \lvert x-u\rvert =\lvert y-v\rvert .
```

**[Theorem 1.1](introduction.md#thm-main).** There exists a dominating set of $k$ distinct squares if and only if

```math
39\le k\le 5\,625.
```

If the placement is an indexed family of squares with repetitions allowed, the condition is simply $k\ge39$. The [indexed theorem](../lean/Queen75/Problem.lean) and the [distinct-square theorem](../lean/Distinct.lean) are stated separately in Lean.

### Contents

Section, theorem and equation numbers agree with the PDF. Section 3 is divided into three pages. Links within the proof lead to the cited equations, theorems and source files.

| Section | Argument | PDF page |
| :--- | :--- | ---: |
| 1 | [The construction and the strategy for the lower bound](introduction.md) | 1 |
| 2 | [Diagonal covers and interpolation](interpolation.md) | 3 |
| 3.1 | [Fully occupied parity classes](occupied-parities.md) | 4 |
| 3.2–3.3 | [Reflection and colour balance](colour-balance.md) | 7 |
| 3.4–3.6 | [The nine vacancy profiles](nine-profiles.md) | 10 |
| 4 | [The common square and two excess occurrences](excess-occurrences.md) | 15 |
| 5 | [The two remaining profiles with a 20 by 19 rectangle](twenty-by-nineteen.md) | 21 |
| 6 | [The last profiles and the equal diagonal counts](equal-counts.md) | 27 |
| 7 | [The unequal split](unequal-counts.md) | 32 |
| 8 | [Integer inequalities and the conclusion of the proof](integer-inequalities.md) | 36 |
| 9 | [Formal verification and reproducibility](formal-proof.md) | 41 |

### A common constraint on four rectangles

Let $X_i,Y_j$ denote the vacant columns and rows of parities $i,j$. Let $D_c,S_c$ be the multisets of differences $v-u$ and sums $v+u$ of the queens of colour $c$. For each colour form the polynomial

```math
P_c(x,y)=\!\prod_{d\in D_c}(y-x-d)\!\prod_{s\in S_c}(y+x-s).
```

Since diagonals preserve colour, $P_0$ vanishes on both $X_0\times Y_0$ and $X_1\times Y_1$, while $P_1$ vanishes on both $X_0\times Y_1$ and $X_1\times Y_0$. Each pair of rectangles thus imposes simultaneous conditions on a single polynomial.

[Interpolation](interpolation.md#lem-interpolation) exploits the common factors. The [final inequality](integer-inequalities.md#lem-dual) uses the same constraint in a different way. It bounds the cost of covering two rectangles by a single sum over their shared labels. Two supplementary notes isolate one step of each argument.

- [Why a 10 by 9 grid needs eighteen diagonals](ten-nine.md) derives the coefficient obstruction by counting signed pairs of subsets. The formal proof checks the particular finite cases directly.
- [An integer certificate at radius 24](certificate.md) follows one case of §8. The [proof in Lean](../lean/Queen75/Exact.lean) uses all three families of certificates.

### References

<a name="ref-1"></a>

**[1]** J. Davies. [γ(Q₄₇) = 25 and bounds for queen domination on odd boards](https://hexagonmath.org/pdf/2611.01246v1). Preprint, 2026.

<a name="ref-2"></a>

**[2]** J. Davies. [Certified queen domination numbers up to n = 74](https://hexagonmath.org/2612.00146v2). Preprint, 2026.

<a name="ref-3"></a>

**[3]** J. Davies. [Dominating n × n chessboards with n/2 queens](https://hexagonmath.org/pdf/2612.00256v2). Preprint, 2026.

<a name="ref-4"></a>

**[4]** S. Neuhaus. [Eigenschaften kleinster dominierender Mengen und Dominanzzahlen von Damengraphen](https://kups.ub.uni-koeln.de/2916/). Doctoral thesis, Universität zu Köln, 2009.

<a name="ref-5"></a>

**[5]** P. R. J. Östergård and W. D. Weakley. [Values of domination numbers of the queen’s graph](https://doi.org/10.37236/1573). *Electronic Journal of Combinatorics* **8** (2001), R29.

<a name="ref-6"></a>

**[6]** S. Dubiel. [Reproducibility artifacts for the queen domination number of the 75 × 75 chessboard](https://doi.org/10.5281/zenodo.25033183). Zenodo, 2026.

### Scope and provenance

This preprint concerns ordinary domination. The [formalization](formal-proof.md) verifies the mathematical statement in Lean. The two supplementary notes accompany the manuscript. OpenAI's ChatGPT and Codex were used extensively in the mathematical arguments, implementation, checks and writing.

[Begin with the construction →](introduction.md)
