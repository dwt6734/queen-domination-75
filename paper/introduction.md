# The 75 × 75 board

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-intro"></a>

The vertices of the queen graph $`Q_n`$ are the squares of an $n\times n$ board. Distinct vertices are adjacent if they share a row, column or diagonal. Write $`\gamma(Q_n)`$ for the least size of a set whose closed neighbourhood is the whole board. Queens may attack one another. If a queen intervenes on a ray to a square, the nearest queen on that ray already attacks it. Thus blocking has no effect on domination.

The case $n=75$ illustrates how little a near cover reveals about the lower bound. A known placement of $38$ queens misses just two of the $5\,625$ squares, both in the same row. Yet a dominating placement of that size would require exactly nineteen queens of each square colour. All $38$ queens of the near cover have the same colour.

<a name="thm-main"></a>

**Theorem 1.1.** We have $`\gamma(Q_{75})=39`$. More explicitly, let $`B=\{0,\dots,74\}^2`$. For every integer $k\ge0$ there exists a map $`i\mapsto (x_i,y_i)`$ from $`\{1,\dots,k\}`$ to $B$ satisfying

```math
\begin{aligned}
&\forall (a,b)\in B\quad\exists i\\
&\quad\bigl(x_i=a\quad\text{or}\quad y_i=b\\
&\qquad\text{or}\quad |x_i-a|=|y_i-b|\bigr)
\end{aligned}
```

if and only if $k\ge39$. If injectivity is required, the range is exactly $39\le k\le 5\,625$.

The bounds $`38\le\gamma(Q_{75})\le39`$ and the near cover come from Östergård and Weakley [[5]](README.md#ref-5). Davies [[1]](README.md#ref-1), [[2]](README.md#ref-2) obtained exact values on several smaller boards. In particular [[2]](README.md#ref-2) reports the values through order $74$ and identifies $75$ as the next unresolved order. Our argument uses the geometry of vacant rows and columns studied in [[4]](README.md#ref-4), [[1]](README.md#ref-1), [[2]](README.md#ref-2) and the interpolation and reflection methods of [[3]](README.md#ref-3). We need such information on several overlapping rectangles at once. A diagonal through a queen can serve more than one rectangle. Keeping the labels common to these rectangles imposes stronger restrictions than applying the single-rectangle bounds separately.

## 1.1 The upper bound

![The 38 original queens and the additional queen that covers both gaps](../docs/cover.svg)

In coordinates starting at zero, the placement of [[5, p. 12]](README.md#ref-5) in the paragraph on $`i(Q_{74})`$, translated by $(37,37)$, and one additional queen are

<a name="eq-witness"></a>**(1.1)** *A cover by 39 queens*

```math
\begin{array}{rrrrr}
(1,23)&(3,45)&(5,59)&(7,37)&(9,17)\\
(11,57)&(13,7)&(15,25)&(17,15)&(19,69)\\
(21,55)&(23,5)&(25,49)&(27,43)&(29,67)\\
(31,21)&(33,3)&(35,31)&(37,63)&(39,51)\\
(41,41)&(43,61)&(45,33)&(47,39)&(49,13)\\
(51,9)&(53,27)&(54,58)&(55,1)&(57,71)\\
(59,65)&(61,11)&(63,29)&(65,19)&(67,53)\\
(69,47)&(71,73)&(73,35)&\mathbf{(37,0)}&
\end{array}
```

The first coordinate is the column. The first $38$ pairs occupy every odd column and row, and also column $54$ and row $58$. To check their diagonal coverage it suffices to consider $(2u,2v)$ with $0\le u,v\le37$. Write $d=v-u$ and $s=u+v$, so $d\equiv s\pmod{2}$ and $\vert d\vert \le\min(s,74-s)$. Direct subtraction and addition in [(1.1)](#eq-witness) show that the half-differences and half-sums of the first $38$ pairs contain, respectively,

```math
\begin{gathered}
[-27,27]_2\cup[-6,8]_2,\\
[10,64]_2\cup[31,45]_2 .
\end{gathered}
```

If $s$ is even and absent then $\vert d\vert \le8$, so only $d=-8$ can be missing, at $s=8$ or $66$. If $s$ is odd and absent then $\vert d\vert \le29$, so only $d=\pm29$ can be missing, at $s=29$. In either case the stated extreme labels are indeed absent. The four candidate pairs $(u,v)$ are $(8,0),(37,29),(0,29),(29,0)$. Row $58$ accounts for the two with $v=29$. This leaves exactly $(16,0)$ and $(58,0)$ on the board.

The final queen, in bold, covers both. The column $37$ is used twice. The $39$ squares are distinct. The file [`Witness.lean`](../lean/Queen75/Witness.lean) verifies the construction and the supplementary program [`recheck.py`](../lean/tools/recheck.py) tests it by following the eight rays from each occupied square.

## 1.2 Strategy for the lower bound

Taking the image of an indexed placement removes repetitions of a square. A dominating set of fewer than $38$ squares can be extended to $38$ distinct squares. It therefore suffices to rule out a dominating set of exactly $38$ squares. We impose no symmetry conditions and no restrictions on shared lines.

A line is *vacant* if it contains no queen. On each axis at least $37$ lines are vacant. Write $`X_i,Y_i`$ for the sets of vacant columns and rows of parity $i$. Sort each pair of cardinalities in decreasing order to obtain the *profile* of the axis. This sorting records sizes only. In using the actual sets we retain their parities. Table [1](#tab-cases) gives the reduction proved in Section [3](occupied-parities.md#sec-profiles), up to transposing the board.

<a name="tab-cases"></a>

**Table 1.** The nine possible pairs of profiles after the initial restrictions.

| Number | Column profile | Row profile | Treatment |
| --- | --- | --- | --- |
| 3 | $(20,18)$ or $(20,17)$ | $(20,18)$ or $(20,17)$ | Section [4](excess-occurrences.md#sec-middle), up to transpose |
| 1 | $(20,19)$ | $(19,18)$ | Section [4](excess-occurrences.md#sec-middle) |
| 1 | $(19,19)$ | $(19,19)$ | Section [4](excess-occurrences.md#sec-middle) |
| 2 | $(20,18)$ or $(20,17)$ | $(19,18)$ | Section [5](twenty-by-nineteen.md#sec-third) |
| 2 | $(19,19)$ or $(19,18)$ | $(19,18)$ | Sections [6](equal-counts.md#sec-four)–[8](integer-inequalities.md#sec-dual) |

In the last two profiles one can select a $19\times19$ product of vacant lines on which only one colour of queen can give diagonal coverage. The split modulo four of each axis has parts of sizes ten and nine. On the largest product, the two numbers of available diagonal labels are $(9,9)$, $(10,10)$, $(9,11)$ or $(11,9)$. The cases of equal and unequal counts use different geometric arguments. Both lead to two almost complete progressions and four additional diagonal entries. The concluding inequalities count the cost of deleting a coordinate, then bound the contribution of each additional entry separately. These bounds continue to hold if two entries coincide.

The proof is computer-assisted. We give the geometric reductions, the algebraic tests and the integer inequalities. Finite verifications are supplied as formal proofs in the accompanying source. We name their principal modules where the tests occur. Section [9](formal-proof.md#sec-verify) specifies how to check the final assertion independently of the notation in the paper.

---

[Contents](README.md) · [Diagonal covers and interpolation →](interpolation.md)
