# Reflection and colour balance

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

## 3.2 Reflection and the two extremal rectangles

<a name="lem-profile-reflect"></a>

**Lemma 3.2.** Suppose $U\times V$ is covered by two lists $D,S$ of length $k$. For each of the following triples $(k,\vert U\vert ,\vert V\vert )$, translating $U$ to mean zero makes $U=-U$ and makes the two shifted label lists equal as multisets.

```math
\begin{gathered}
(k,k+2,k)\quad(k=8,10,18,38),\\
(38,40,37),\\
(k,k+1,b)\quad(k=9,19,\ b=k,k+1).
\end{gathered}
```

For the squares, centring both axes makes them equal and the common labels symmetric.

**Proof.** For $a=\vert U\vert$, $b=\vert V\vert$, compare [(2.2)](interpolation.md#eq-interpolation) on $(U,V,D,S)$ and $(-U,V,S,D)$ after centring $U$. At the first possibly unequal order $r$, put $`M=E_r(-U)-E_r(U)`$, $`T=E_r(D)-E_r(S)`$. The reciprocal series reverses the sign of the first differing coefficient. Thus $`P_iM+Q_iT=0`$ for $0\le i\le a+b+r-2-2k$, where

```math
\begin{aligned}
P_i&=C_{k,k}(a-1-i+r),\\
Q_i&=C_{k-r,k}(a-1-i)\\
&\quad{}-C_{k,k-r}(a-1-i).
\end{aligned}
```

Omit the second term for $`r>k`$. The rank test in [`ReflectRank`](../lean/Queen75/ReflectRank.lean) runs over $`1\le r<a`$. When $`r>k`$ one has $`P_2\ne0`$. For $r\le k$ equal to one or even, $M=0$ and $`Q_0\ne0`$ (use $`Q_2`$ at $r=k$). Otherwise $`P_0Q_2-P_2Q_0\ne0`$. The six pairs $(k,a)$ used in these integer checks are $(8,10)$, $(10,12)$, $(18,20)$, $(38,40)$, $(9,10)$ and $(19,20)$. This proves equality by induction, since $a$ is even at the last order. At $r=a$ the axis coefficient is unchanged by reflection since $a$ is even, and the two label polynomials have degree at most $`k<a`$. Equality of lengths restores any zero entries in the lists. For integral $U$, twice the centre is integral, and the centre itself is integral for a one-parity axis.

In a square apply the result on both axes. Tightness precludes repetitions by Lemma [2.1](interpolation.md#lem-perimeter). The common label set is symmetric of odd size $k$ and contains zero. If $A$ is the larger of the two positive axis maxima, pairing it with the opposite positive radii $y$ requires a label of magnitude $A-y$ or $A+y$. These pairs are disjoint, so the opposite maximum must also be $A$. The $(k-1)/2$ positive labels now recover the smaller radii on *both* axes by $\ell\mapsto \vert A-\ell\vert$. ∎

<a name="lem-profile-radii"></a>

**Lemma 3.3.** There are exactly 88 pairs $(Z,K)$ consisting of a symmetric one-parity set $Z\subseteq[-37,37]\cap\mathbb{Z}$ of size 20 and a symmetric set $K$ of 19 even integers covering $Z\times Z$ in both directions with the same list.

**Proof.** For $19\le A\le37$ take all nine-element subsets $B$ of the positive integers below $A$ congruent to $A$ modulo two. For $`x>y`$ in $B$, discard the subset if neither $\vert A-(x-y)\vert$ nor $\vert A-(x+y)\vert$ belongs to $B$. For each surviving $B$ select exactly one of $A-y,A+y$ for each $y\in B$. Keep a selection precisely when it meets $`\{x-y,x+y\}`$ for all $`x>y`$ in $B$. The preceding proof establishes necessity, and adjoining both signs and the zero label gives sufficiency. The two stages in [`RadiiBits`](../lean/Queen75/RadiiBits.lean) encode subsets and selections by bits. The theorem [`Radii.classified`](../lean/Queen75/Radii.lean) proves equivalence with the table, including the first discard test. ∎

We also need the symmetric rectangle of dimensions $(k+2)\times k$ with even $k$ and a common symmetric set of $k$ labels. Let $A,B$ be the respective maxima. If $A\le B$, the positive labels project to at most $k$ columns on the top edge, impossible. Write $`g=A-B>0`$. For positive labels $p$ the $k$ projections $\pm(p-A)$ on the right edge are exactly the rows, so $p\ge g$. Then the projections $\pm(p-B)$ exhaust the open top edge, with no collisions. In particular $p=B$ would project twice to zero. There is no room for $A+B$, which would project to the endpoints, so $g$ is forced at the corner. For $`p>g`$, the cell $(g-B,p-A)$ requires $p-2g$ or $p-2B$. The latter would make $`2B-p>-g`$ a label, hence positive, colliding with $p$ on the top edge. Thus $p-2g$ is a positive label. This proves the [`WideSymm`](../lean/Queen75/WideSymm.lean) formula

<a name="eq-profile-wide"></a>**(3.5)** *The symmetric rectangle*

```math
\begin{aligned}
p&=g,3g,\ldots,(k-1)g,\\
U&=\{\pm A\}\cup\{\pm(p-B)\},\\
V&=\{\pm(p-A)\}.
\end{aligned}
```

## 3.3 Exclusion of the split into 18 and 20 queens

<a name="prop-profile-balance"></a>

**Proposition 3.4.** Both colours occur 19 times and $`17\le x_i,y_j\le20`$.

**Proof.** All four classes are nonempty by Lemma [3.1](occupied-parities.md#lem-profile-orthodox). Summing [(3.2)](occupied-parities.md#eq-prof-count) for one colour gives $`74\le4g_c+4`$, so $`18\le g_c\le20`$. Summing over the other axis gives $`16\le x_i,y_j\le21`$. If a colour occurs 18 times, at least one of its two rectangles has side sum at least 37. Thus its two parity groups cannot each have nine queens, for both coordinate sums would be odd in [(3.3)](occupied-parities.md#eq-prof-cov). For colour 1, the lower and upper bounds on $`x_0+y_1`$ and $`x_1+y_0`$ would require $`g_{01},g_{10}\ge9`$, a contradiction. For colour 0 they give $`g_{00}\ge9`$, $`g_{11}\ge8`$, forcing $`(g_{00},g_{11})=(10,8)`$. Then $`x_1+y_1=38`$, so both are even. After transposition the only possibility is

```math
\begin{gathered}
(x_1,y_1)=(20,18),\quad (g_{10},g_{01})=(9,11),\\
17\le x_0\le18,\quad 19\le y_0\le20 .
\end{gathered}
```

Call colours 0 and 1 red and blue, respectively.

Use Lemma [3.2](#lem-profile-reflect) on $`X_1\times Y_1`$ and centre the columns. The two red label lists coincide in an 18-element set. Close $`X_0`$ under this same reflection. Zero is impossible there, as it would put $`Y_0`$ inside the 18 labels. The closure therefore has even size and by the perimeter bound has size 18. On the rectangle with even translated columns, separate the two residues on each axis modulo four. Both label residues occur, since some red queen has an odd translated column. If their sizes are $c,18-c$, the two opposite rectangles for each residue have side sums at most $2c+2$ and $2(18-c)+2$, respectively, whenever nonempty. Each axis has at least 18 elements and their sum is at least 37. If a residue part is empty the two surviving bounds with a shared full axis would give $2\cdot18+18\le40$, or a single rectangle would require $37\le2\cdot17+2$. Hence all parts are present and summing opposite bounds gives $c=9$.

On the rectangle with odd translated columns choose nine or ten columns in one residue and ten rows in one residue. Negation exchanges the two column residues, so each has half the columns. The only possible difficulty is the $20$ by $18$ product with rows split $9+9$. In that event the same ten columns against each nine-row class give two reflections with the same column centre and the label classes interchanged. For the two classes $`H_0,H_1`$ and the column centre $c$ we get $`H_0+2c=H_1`$ and $`H_1+2c=H_0`$. This gives a period $4c$ of a finite nonempty set. Hence $c=0$, impossible for ten symmetric odd columns of one residue modulo four. Now reflect the selected rectangle after transposition. The reflection interchanges the two label classes, giving a common integral row centre of parity equal to the selected rows. The $18$ rows in $`Y_1`$ are closed under this reflection by tightness. This is the argument of [`ExSplit`](../lean/Queen75/ExSplit.lean) and [`ExCentre`](../lean/Queen75/ExCentre.lean).

The centred red labels are odd. Apply [(3.5)](#eq-profile-wide) to $`X_1\times Y_1`$. Its spacing is odd and $`17g<2A\le72`$, so $g=1$ or 3. The reflected closure of $`Y_0`$ cannot include zero, since then the 18 reflected columns from $`X_0`$ would equal the red label set. All ten red queens in that column parity would have columns in this set, by taking half-differences of two odd multiples of $g$ and using the column parity. This would account for at most $18+11$ of the 38 board columns of that parity. Hence this row closure has size 20 by parity and perimeter. Apply [(3.5)](#eq-profile-wide) to the second product transposed, with maximum $F$ and the same spacing, the least positive label.

For $g=3$ both red coordinates are divisible by three. No real vacancy can be a multiple of three, since then its opposite class must consist of multiples of three and fits at most 13 such coordinates of one parity. Split the blue rectangle $`X_1\times Y_0`$ into four products modulo three. Each part on each axis has size at least $19-13$. In the four perimeter inequalities each zero-residue label occurs twice and every other label once. Thus at least $2(20+19)-8-40=30$ blue labels are multiples of three. At least $75-25-38=12$ blue queens have column not divisible by three, allowing at most $40-12=28$ such labels.

For $g=1$, write $B(A,F)$ for the integers $s$ satisfying

```math
\begin{cases}
A-18\le |s|\le A & s-A\text{ even},\\
F-17\le |s|\le F-1 & s-A\text{ odd}.
\end{cases}
```

The two vacancy axes lie in $B(A,F)$ and $B(F,A)$, respectively. Indeed [(3.5)](#eq-profile-wide) gives these bands, with $A,F\ge19$ by the size-20 sets and $A\equiv F\pmod{2}$. We have $A\le36$. At most one reflected row was added, so the pairs $F,F-2$ and $-F,2-F$ each contain a real row and one extreme is real. Thus $2F-2\le74$. In the parity containing the 20 columns, the 37 board columns consist of at most 20 band columns, $A-19$ inner columns and nine blue columns, since red magnitudes are at most 17. The analogous row count has 38 board rows. Hence $A\ge27$, $F\ge28$.

Let $`p_{A,F}(s)`$ equal zero in the band and $\min(s^2,400)$ outside. Write $`C_R,C_B`$ for sums over the two colours of $`p_{A,F}(s)+p_{F,A}(t)`$ at $(s,t)$, and $`I=\mathbf{1}_{A=27}`$. The capped square sum on 75 consecutive integers is at least 19340. Each band removes at most $38\cdot400$. At $A=27$ the column band contains $\pm9,\pm11,\pm13$. These six entries alone reduce its upper allowance by $`2(319+279+231)=1658>1600`$. All lines outside the bands are occupied. Thus

```math
\begin{aligned}
C_R+C_B&\ge8280+1600I,\\
C_R&\le2\sum_{j=1}^9(2j-1)^2=1938 .
\end{aligned}
```

Let $\mu(l)$ count intervals of radius 18 containing $l$, with centres $\pm(A-F),\pm(A+F-18)$ counted with multiplicity. On the four sign products of $`X_1\times Y_0`$ the possible labels in each direction lie in these intervals. Summing the perimeter bounds therefore requires $\sum\mu(l)\ge70$, counting distinct blue labels once per direction. Set

```math
\begin{aligned}
c(l)&=l^2\mathbf{1}_{\lvert l\rvert \le18}\\
&\quad{}+800I\mathbf{1}_{\lvert l\rvert =18+\lvert A-F\rvert },\\
e(l)&=\max(0,800\mu(l)-c(l)).
\end{aligned}
```

The pointwise estimate in [`ExPoint`](../lean/Queen75/ExPoint.lean) is

```math
\begin{aligned}
&2(p_{A,F}(s)+p_{F,A}(t))\\
&\quad{}+e(t-s)+e(t+s)\le3200\\
&\qquad(s\equiv t\pmod{2}).
\end{aligned}
```

One direct finite verification loops over the indicated ranges of $A,F$ with matching parity, and $-74\le s,t\le74$ of matching parity, sufficient for actual queens since the centres lie within the board. The formal proof uses interval inequalities for all integers. The credit sum over distinct even labels in one direction is at most $2280+1600I$. Keeping just one occurrence per label in the nonnegative terms gives

```math
\begin{aligned}
&2C_B+800\cdot70\\
&\quad\le20\cdot3200+2(2280+1600I).
\end{aligned}
```

Thus $`C_R+C_B\le8218+1600I`$, a contradiction.

Both colours now have 19 queens. Each vacancy count is at most 21, and equality would force a tight $21$ by $19$ rectangle since the other axis has at least 37 entries. This violates tight parity. The lower bound 17 follows at once. ∎

**Remark 3.5.** This already restricts any attempt to modify the near cover in [(1.1)](introduction.md#eq-witness). In the original coordinates at least 18 even columns and 18 even rows are occupied. Counting occurrences gives $`2g_{00}+19\ge36`$, so $`g_{00}\ge9`$ and $`g_{11}\le10`$. Of the first 38 squares in [(1.1)](introduction.md#eq-witness), 37 are odd in both coordinates. A dominating set of size 38 could therefore retain at most eleven of the squares. This necessary condition is [`new_cells_at_least_27`](../lean/Queen75/Retention.lean) in [`Retention.lean`](../lean/Queen75/Retention.lean).

---

[← Fully occupied parity classes](occupied-parities.md) · [Contents](README.md) · [The nine vacancy profiles →](nine-profiles.md)
