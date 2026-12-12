# The domination number of the 75 × 75 queen graph

Junseo Lee · [Zenodo archive, v1.0](https://doi.org/10.5281/zenodo.25116371)

[Read the paper](paper/README.md) · [PDF](Queen75.pdf) · [Lean theorem](lean/Queen75/Problem.lean) · [Verification](docs/verification.md) · [한국어](docs/README.ko.md)

A queen covers its own square and every square in its row, column or either diagonal. What is the minimum number of queens needed to cover all 5,625 squares?

In 2001, [Östergård and Weakley](https://doi.org/10.37236/1573) narrowed the answer to 38 or 39. Their placement of 38 queens leaves just two squares uncovered. We prove that every placement of 38 misses a square. Thus

```math
\boxed{\gamma(Q_{75})=39}
```

Queens may attack one another. The question of independent domination is separate.

### Two squares in one row

Number the columns and rows from 0 to 74. In the [construction](paper/introduction.md#eq-witness) the two missing squares are $(16,0)$ and $(58,0)$. A queen at $(37,0)$ covers both.

![The 38 dark points mark the placement of Östergård and Weakley. The green diamond covers the two red rings on the bottom row.](docs/cover.svg)

### How many queens would have to move?

Let $g_{ij}$ count queens whose column and row have parities $i$ and $j$, respectively. By [Proposition 3.4](paper/colour-balance.md#prop-profile-balance), a cover of size 38 would have 19 queens of each colour and at most 20 vacant lines of each parity on either axis.

There are 38 even columns and 38 even rows, so at least 18 of each must be occupied. Counting the even coordinates of the queens gives

```math
36 \le 2g_{00}+g_{01}+g_{10}=2g_{00}+19.
```

Hence $g_{00}\ge9$ and $g_{11}=19-g_{00}\le10$. Of the original 38 queens, all but the queen at $(54,58)$ have both coordinates odd. At most eleven of their squares could be retained. This already forces [at least 27 replacements](lean/Queen75/Retention.lean).

### The obstruction for arbitrary placements

Let $X$ and $Y$ be the vacant columns and rows. Only diagonals can cover $X\times Y$. Splitting each axis by parity gives four rectangles. The two rectangles of each colour have to share the same lists of diagonal labels. The proof exploits this constraint twice, first [by interpolation](paper/interpolation.md) and finally [by summing integer inequalities](paper/integer-inequalities.md).

For a hypothetical cover by 38 queens, the counts of vacant lines reduce, up to transposition, to [nine profiles](paper/nine-profiles.md#prop-profile-nine). Two survive the first exclusions. A split modulo four leads to the [equal](paper/equal-counts.md) and [unequal](paper/unequal-counts.md) cases. [The final argument](paper/integer-inequalities.md#conclusion) closes both.

Two short notes give details of individual steps.

- [Why a 10 by 9 grid needs eighteen diagonals](paper/ten-nine.md) gives a uniform argument for consecutive side lengths.
- [An integer certificate at radius 24](paper/certificate.md) works through one exclusion from the stored coefficients to the final strict inequality.

### Formal verification

The [Lean 4 statement](lean/Queen75/Problem.lean) uses only bounded coordinates and integer differences. The [lower bound](lean/Queen75/Exact.lean#L58) permits repeated squares. For [placements on distinct squares](lean/Distinct.lean), a cover of size $k$ exists exactly when $39\le k\le5625$.

```sh
git clone https://github.com/dwt6734/queen-domination-75.git
cd queen-domination-75
python3 verify.py witness
python3 verify.py formal
```

The first check uses Python 3.10 or later. The second also needs Lean 4.19.0 and Lake. All certificate inequalities are checked in Lean. See the [proof guide](docs/proof-guide.md), [rebuild instructions](docs/verification.md) and [recorded axiom audit](logs/verification.txt).

### Provenance

[Jason Davies](https://hexagonmath.org/2612.00146v2) reported the values through order 74. [Sławomir Dubiel](https://doi.org/10.5281/zenodo.25033183) also reported 39 for order 75 using reductions and a SAT computation. The Lean proof here does not rely on that computation. See the [references](paper/README.md#references) for the preceding results and methods.

This repository accompanies a preprint. OpenAI's ChatGPT and Codex were used extensively in developing the mathematical arguments, writing the formal proofs, preparing the computational checks and drafting the exposition. Independent builds and mathematical comments are welcome.

### Licenses

- The [paper](Queen75.pdf), its [LaTeX and Markdown sources](paper/), the Markdown documentation and the original figures are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY-4.0.txt).
- The Lean proofs and all other Lean and Python source files are licensed under the [MIT License](LICENSE-MIT.txt).

Third-party material remains subject to its original terms.
