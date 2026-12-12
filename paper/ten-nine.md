# Why a 10 by 9 grid needs eighteen diagonals

Let $X,Y$ be finite sets of real numbers. A *difference diagonal* has equation $y-x=d$ and a *sum diagonal* has equation $y+x=s$. Let $D,S$ be finite sets of labels such that each $(x,y)\in X\times Y$ satisfies $y-x\in D$ or $y+x\in S$. We prove

```math
\begin{gathered}
|X|=n+1,\quad |Y|=n,\quad n\ge1\\
\Longrightarrow\quad |D|+|S|\ge2n.
\end{gathered}
```

The spacings on the two axes are arbitrary. If both sets consist of consecutive integers, the $2n$ difference diagonals alone suffice.

### A coefficient that must vanish

Suppose that $\vert X\vert =p+1$ and $\vert Y\vert =q+1$. If a cover uses at most $N=p+q$ diagonals, add lines if necessary to obtain exactly $N$. Let $D,S$ be the lists of difference and sum labels, with $\vert D\vert =a$. Form

```math
P(x,y)=\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s).
```

For a set $Z$ define the linear functional

```math
L_Z(f)=\sum_{z\in Z}\frac{f(z)}{\prod_{w\in Z\setminus\{z\}}(z-w)}.
```

By Lagrange interpolation, $`L_X`$ kills powers below $p$ and sends $x^p$ to $1$. Likewise $`L_Y`$ kills powers below $q$ and sends $y^q$ to $1$. Thus among monomials of total degree at most $N$, only $x^py^q$ contributes to $`L_X L_Y`$. Since $P$ vanishes on the grid, its coefficient at this monomial vanishes. Taking the homogeneous part of degree $N$ gives

```math
K_p(a):=[t^p](1-t)^a(1+t)^{N-a}=0.
```

### Interchanging degree and multiplicity

For each pair of subsets $A,B$ of an $N$-element set, with $\vert A\vert =a$ and $\vert B\vert =p$, give the pair weight $(-1)^{\vert A\cap B\vert }$. Summing first over $B$ and then reversing the order gives

```math
\binom{N}{a}K_p(a)=\binom{N}{p}K_a(p).
```

Take $p=n$ and $q=n-1$. The polynomial on the right factors as

```math
(1-t)^n(1+t)^{n-1}=(1-t)(1-t^2)^{n-1}.
```

The coefficients of $t^{2j}$ and $t^{2j+1}$ are $(-1)^j\binom{n-1}{j}$ and its negative for $`0\le j<n`$. Neither vanishes. This contradicts $`K_p(a)=0`$ for every possible $a$, proving the claim.

A similar argument applies to squares. If $p=q=n$, the polynomial on the right is $(1-t^2)^n$. A cover of an $(n+1)\times(n+1)$ grid by exactly $2n$ diagonals must therefore have odd counts in both directions.

### The two mixed rectangles

Consider the selected $19\times19$ product of vacant columns and rows in [§6 of the paper](equal-counts.md). Assume the [split into ten and nine](../lean/Queen75/FourUniform.lean) on each axis. Write $a,b$ for the residues modulo four of the two larger parts. Of the nineteen queens of the required colour, let $d$ count difference labels congruent to $b-a$ and $s$ count sum labels congruent to $b+a$, retaining multiplicities.

Moving to a smaller part on just one axis shifts both label residues by two. Hence the $10\times9$ and $9\times10$ rectangles use the *same* complementary lists. The [interpolation bound](interpolation.md#lem-interpolation) in the form just proved gives

```math
(19-d)+(19-s)\ge18.
```

A $u\times v$ product with $u,v\ge2$ has $2(u+v-2)$ points on its perimeter. Each diagonal covers at most two of these, giving the lower bound $u+v-2$. This bound still holds for a single row or column, where each diagonal covers at most one point. The $10\times10$ rectangle therefore requires $d+s\ge18$. Together the two bounds give $18\le d+s\le20$.

Two further [residue counts](../lean/Queen75/FourSplit.lean) complete the calculation. The nine queens matching both selected parities contribute zero or two labels each, and the other ten contribute one each. Thus $d+s$ is even.

On the other product of this colour, obtained by changing both parities, each axis has at least 18 elements. Both residues occur on each axis. Indeed, if neither axis split, one pair of label lists would need at least 34 entries, but only ten queens match both parities, so at most $2\cdot10+9=29$ entries are available. If just one axis split, the two rectangles would need at least $2\cdot18+18-4=50$ entries in all, exceeding 38.

Shifting the reference residues to $a+1,b+1$ preserves the difference residue and exchanges the sum residues. Averaging the perimeter bounds on each pair of opposite rectangles gives

```math
d+19-s\ge16,\qquad 19-d+s\ge16.
```

Indeed, the four side counts of two opposite rectangles sum to at least 36. Thus $\vert d-s\vert \le3$. When $d+s=18$, the square case forces $d,s$ odd. The only remaining possibilities are

```math
(d,s)\in\{(9,9),(10,10),(9,11),(11,9)\}.
```

The Lean proof uses the [coefficient test](../lean/Queen75/Unpaired.lean) and the [finite classification](../lean/Queen75/FourSplit.lean). The signed count above gives a uniform proof for adjacent side lengths.

[Return to the paper](README.md)
