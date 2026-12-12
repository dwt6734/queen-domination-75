# The last profiles and the equal diagonal counts

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-four"></a>

Every vacant parity class now has size at most 19. Each axis has at least 37 vacancies and the two totals add to at most 75. In particular all four classes have size at least 18 and on at least one axis the 38 queen coordinates are distinct.

## 6.1 A distinguished product and its residues modulo four

Write the numbers of queens by column and row parity, in that order, as the entries of

```math
\begin{pmatrix} a_0&b_0\\19-b_0&19-a_0 \end{pmatrix}.
```

There are 38 even and 37 odd lines on either axis. At least 19 even and 18 odd lines are occupied. Hence each of $`a_0+b_0`$ and $`a_0+19-b_0`$ lies between 19 and 20. Adding gives $`a_0=10`$ and then $`b_0\in\{9,10\}`$. Choose the off-diagonal position $(i,j)$ with entry 9. The numbers of queens on the two corresponding classes of lines are precisely $19-i$ and $19-j$. Each attains the lower bound on the number of distinct occupied lines in its class. Consequently

```math
\begin{aligned}
&|X_i|=|Y_j|=19,\\
&(|X_j|,|Y_i|)\\
&\quad\in\{(18,18),(18,19),(19,18)\}.
\end{aligned}
```

The nine queens of type $(i,j)$ have distinct columns and distinct rows. We call them the matching queens. Both $`X_i\times Y_j`$ and $`X_j\times Y_i`$ use colour one.

<a name="lem-split4"></a>

**Lemma 6.1.** The classes $`X_i,Y_j`$ both split as $10+9$ modulo four. Let $a,b$ be the residues of the larger parts. The counts $d,s$ of entries in $`D_1,S_1`$ of residues $b-a,b+a$, respectively, satisfy

```math
(d,s)\in\{(9,9),(10,10),(9,11),(11,9)\}.
```

In the unequal cases both complementary classes have size 18, and each of their parts modulo four has size between 8 and 10.

**Proof.** In any parity product fix a column residue and a row residue modulo four. The corresponding pair of diagonal residues also serves the opposite rectangle obtained by adding two on both axes. The two other rectangles use the remaining pair. A queen with the two specified parities contributes zero or two entries to the first pair, and a queen of the same colour with the other parities contributes one. Thus each pair has between 9 and 29 entries. On the selected product $d+s$ is even.

All parts are nonempty. Here we use the perimeter bound also when one side has size one, in which case each label covers at most one cell. If one axis were unsplit and the other split, the two bounds would require at least $2\cdot18+18-4=50$ entries. If neither were split, one pair would need at least 34. On any product, averaging the bounds on opposite rectangles gives at least 16 entries per pair. Moving the reference residues from $(a,b)$ to $(a+1,b+1)$ keeps the difference residue and exchanges the sum residues. Hence $d+19-s,19-d+s\ge16$.

Choose $a,b$ to be residues of the larger parts of $`X_i,Y_j`$ and write $x,y$ for their respective sizes. Both lie in $[10,18]$. Let $P(x,y;d,s)$ mean that $`x+y<d+s+2`$, or that equality holds and

```math
[z^{x-1}](1-z)^d(1+z)^s=0 .
```

The equality test is the top coefficient of the vanishing polynomial. Let $Q(x,y,t,r;d,s)$ be the conjunction of $P$ on $(x,y),(t,r)$ with counts $(d,s)$ and on $(t,y),(x,r)$ with counts $(19-d,19-s)$. For $10\le x,y\le18$ and $0\le d,s\le19$, retain

```math
\begin{gathered}
Q(x,y,19-x,19-y;d,s),\\
d+s\equiv0\pmod{2},\qquad |d-s|\le3.
\end{gathered}
```

The first two columns below list the surviving tuples. To compute the counts put $`M=\vert X_j\vert`$, $`N=\vert Y_i\vert`$, and let $k,l$ count their parts in residues $a+1,b+1$. For $`1\le k<M`$, $`1\le l<N`$, $0\le u,v\le19$ impose

```math
\begin{aligned}
&Q(k,l,M-k,N-l;d,19-s),\\
&Q(x,l,19-x,N-l;u,v),\\
&Q(k,y,M-k,19-y;19-u,v).
\end{aligned}
```

Here $u,v$ are the colour-zero counts for $(a,b+1)$. At $(a+1,b)$ only the difference residue changes. The entries count surviving $(k,l,u,v)$ for each choice of $(M,N)$. The two choices $(19,18)$ and $(18,19)$ give identical counts in each row, shown in the last column.

| $x=y$ | $(d,s)$ | $M=N=18$ | $M+N=37$ |
| ---: | --- | ---: | ---: |
| 10 | $(9,9)$ or $(10,10)$ | 36 | 24 |
| 10 | $(9,11)$ or $(11,9)$ | 12 | 0 |
| 11 | $(9,11)$ or $(11,9)$ | 0 | 0 |

Counts are per choice in the second column. In the row with 12, $`k\in\{8,9,10\}`$, $`u,v\in\{9,10\}`$ and $l=18-k$ for $d=9$, $l=k$ for $s=9$. These tests use only the binomial expansion of $P$. They combine the reductions of [`FourSplit`](../lean/Queen75/FourSplit.lean), [`FourRepeat`](../lean/Queen75/FourRepeat.lean) and [`FourUniform`](../lean/Queen75/FourUniform.lean). ∎

For a direct derivation of the four possible label counts once the two splits are known, see [the two mixed rectangles](ten-nine.md#the-two-mixed-rectangles).

## 6.2 Completion at equal counts

Suppose $d=s$. Translate by subtracting centres $p,q$ on the column and row axes, to be specified below. Write $X,Y$ for the translated selected classes and $T,R$ for their complements among vacancies. Write $D,S$ for the translated colour-one lists. The pieces of size ten will be called major and those of size nine minor.

<a name="lem-complete4"></a>

**Lemma 6.2.** There are integers $p\equiv i$, $q\equiv j$ modulo two and a symmetric set $J$ of nine multiples of four, containing zero, with the following properties. The two nine-entry diagonal lists become $J$ in both directions. There is a symmetric ten-point set $W$ of a single even residue modulo four, covered on $W\times W$ by $J,J$. Except for a central case specified below there is a second such set $V$ of the other even residue, covered on $V\times V$ by $J,J$. The two columns of the table give the vacancy sets for the two choices of $(d,s)$.

| Vacancy set | $(9,9)$ | $(10,10)$ |
| --- | :---: | :---: |
| Major columns | $W$ | $W$ |
| Major rows | $W$ | $V$ |
| Minor columns | $`V\setminus\{m\}`$ | $`V\setminus\{m\}`$ |
| Minor rows | $`V\setminus\{n\}`$ | $`W\setminus\{n\}`$ |

In the central case $(d,s)=(9,9)$ and both minor sets equal $J$.

**Proof.** The two lists of length nine cover the major square when $d=9$, and the two major-by-minor rectangles when $d=10$. Apply Lemma [3.2](colour-balance.md#lem-profile-reflect) with the ten-point side first, once for columns and once for rows. These are the $10\times10$ and $10\times9$ applications in [`LargeSquare`](../lean/Queen75/LargeSquare.lean). The major sets are symmetric about $p,q$ respectively. Their extreme elements have the same residue modulo four on each axis, so the centres are integral and have the stated parities. Before translation the supports $D',S'$ of the nine-entry lists satisfy

```math
S'=D'+2p=2q-D'.
```

The two supports have the same size. The perimeter bound gives at least 17 distinct entries across the two directions, so both supports have size nine. Hence $D'-(q-p)=S'-(q+p)$ is a symmetric set $J$ of size nine. Its unique residue modulo four is zero because $0\in J$.

With labels $J,J$ the cover is invariant under negation of either coordinate and under transposition. A nine-point side avoiding zero has at least ten points after adjoining its negatives. A side containing zero forces the opposite side into $J$. In a $10\times9$ rectangle the latter is impossible. In the $9\times9$ square it forces the opposite side to equal $J$, which in turn forces the original side to equal $J$.

In every other case the perimeter bound on the completed product forces both sides to have size ten. They must coincide. Indeed, if one positive maximum strictly exceeded the other, its pairings with the five positive radii opposite would require five distinct nonzero label magnitudes, while $J$ has only four. With equal maxima $`a_*`$, the four smaller radii on either side are exactly $`\{\vert a_*-k\vert :k\in J,\ k>0\}`$ by the same count. Applying this to each completed square gives the table. ∎

## 6.3 The paired squares

The other two diagonal sublists, denoted by $F,G$, now have length ten each. All their entries are $2$ modulo four. A useful test for their existence associates to every required cell $(x,y)$ an edge from $y-x$ to $y+x$ in a bipartite graph, with the two directions kept separate. A matching of 21 edges rules out a cover by $F,G$, since a label can meet at most one edge of the matching.

<a name="lem-paired4"></a>

**Lemma 6.3.** The central case is impossible. For the other cases put $`w=W\cap\mathbb{Z}_{>0}`$, $`v=V\cap\mathbb{Z}_{>0}`$, $`k=J\cap\mathbb{Z}_{>0}`$. The following table gives the numbers of ordered triples left by the diameter, square and matching tests.

| Restriction | Count |
| --- | ---: |
| One completed square, pairs $(w,k)$ allowing a deletion | 65 |
| Two squares, common $k$ and joint diameter bounds | 86 |
| After the matching test, $`k=\{4,8,12,16\}`$ | 19 |
| After the matching test, $`k=\{12,24,36,48\}`$ | 8 |

In the first group of 19 triples, $w$ and $v$ are the two residue classes of $`\{A-18,A-16,\ldots,A\}`$ for even $20\le A\le38$.

**Proof.** Here are explicit enumeration rules. Choose five increasing positive even radii in $[1,74]$ of the same residue modulo four, with the two largest adding to at most 74. This last constraint survives one deletion since at least one pair of opposite signs on two distinct radii remains. For the largest radius $`a_*`$, choose one of $`a_*-r,a_*+r`$ for each smaller radius $r$. The four pairs are disjoint and exhaust the four available positive labels. Keep exactly the choices for which $t-r\in k$ or $t+r\in k$ whenever $`r<t`$ are chosen radii. This gives the 65 pairs.

For the central case require $w$ to have residue two, all radii in $w,k$ to be at most 37, and $J\times J$ to be covered by $J,J$. There are ten choices. Only two avoid a matching of size 21 on $W\times J$. Both have $`k=\{4,8,12,16\}`$, with $`w=\{b,b+4,\ldots,b+16\}`$ for $b=2,6$. In either choice the only possible matching queen coordinates of magnitude at most 19 belong to $`\{-2,2\}`$, since all the other even coordinates there are vacant. At least five matching queens have both magnitudes at least 20, and each contributes a label of magnitude at least 40. Yet the 18 entries from $J,J$ and at least $10+9-2=17$ entries from $F,G$ used on $W\times J$ all have magnitude at most 38. This leaves only three entries available.

For the paired case combine two of the 65 choices with equal $k$, opposite even residues, $\max w\le37$ and $\max w+\max v\le74$. Indeed $W$ is present in full among the columns and at least one sign of every radius in $v$ is present on that same axis. Of the resulting 86 triples retain a triple if at least one of the following tests succeeds.

1. The graph on $W\times V$ has matching number at most 20.
2. For some ordered pair $m,n\in V$, possibly equal, the graph on the union of $`W\times(V\setminus\{n\})`$ and $`(V\setminus\{m\})\times W`$ has matching number at most 20.

The first test is necessary for $d=10$ and the second for $d=9$. The table follows by augmenting paths in these graphs. For the 19 triples in the first group, each $`A<38`$ occurs in both orders and at $A=38$ the set $w$ has maximum 36. The formal checks in [`FourthSoloProof`](../lean/Queen75/FourthSoloProof.lean), [`FourthPair`](../lean/Queen75/FourthPair.lean) and [`FourthPatterns`](../lean/Queen75/FourthPatterns.lean) use explicit exclusions. For instance, the last check supplies matchings on the rejected triples. ∎

## 6.4 Forcing the short labels

For any integer $`A>18`$ set

```math
\begin{aligned}
Z_A&=\{\pm(A-2j):0\le j\le9\},\\
K&=\{-16,-14,\ldots,16\}.
\end{aligned}
```

Write $\sqcup$ for concatenation with multiplicities, disregarding order.

<a name="prop-band4"></a>

**Proposition 6.4.** Under the equal-count hypothesis the selected classes and the diagonal lists have the form

```math
\begin{aligned}
X&=Z_A\setminus\{m\}, &Y&=Z_A\setminus\{n\},\\
D&=K\sqcup\{e,f\}, &S&=K\sqcup\{g,h\},
\end{aligned}
```

where $`A\in\{24,26,\ldots,36\}`$, $`m,n\in Z_A`$ and $e,f,g,h\equiv2\pmod{4}$. Every translated board coordinate has magnitude at most $76-A$, and the complementary vacancies $T,R$ are odd.

**Proof.** First exclude $A=38$ in the group of 19 triples. Even after one deletion the span on each axis is at least 74. One selected class has odd original coordinates, of span at most 72. For $A=20$ the only possible matching coordinates of magnitude at most 19 on an axis are zero and the deleted point. As in the central case, at least five matching queens need a label of magnitude at least 40. The $W$ by $V$ rectangle, possibly with one row removed, requires at least 17 entries of magnitude at most $\max w+\max v=38$ in addition to the 18 small entries from $J,J$. This is impossible.

We treat the remaining 16 triples with $`k=\{4,8,12,16\}`$ and the eight triples with $`k=\{12,24,36,48\}`$ together. Put $\lambda=1$ in the first case and $\lambda=3$ in the second. For each $b$ in the following display consider $(x,y)\in W\times V$ with $\vert y-x\vert =b$. For $\lambda=1$ retain only pairs with $`\vert y+x\vert >b`$, and for $\lambda=3$ retain only pairs with $3\nmid y+x$. The number of distinct retained sums is

```math
\begin{array}{c|rrrr}
b & 2\lambda & 6\lambda & 10\lambda & 14\lambda\\ \hline
\#\{y+x\} &18&14&10&6 .
\end{array}
```

For $\lambda=1$ these are twice the numbers of pairs of positive radii at the indicated distances in the progression. The sum and absolute difference determine the unordered pair, and the residues determine the order. For $\lambda=3$ the count on each of the eight triples of Lemma [6.3](#lem-paired4) is obtained by testing $y=x\pm b$ for the ten values of $x$. These are the checks in [`FourthCore`](../lean/Queen75/FourthCore.lean) and [`FourthDegrees`](../lean/Queen75/FourthDegrees.lean).

Suppose a signed difference $t=\pm b$ is absent from $F$. Every retained sum must occur in $G$, with at most two exceptions. To see this, choose the order $(x,y)$ or $(y,x)$ giving difference $t$. The lists $F,G$ cover both orientations of $W\times V$ after omission of column $m$ and row $n$ wherever they occur. A missing column or row can therefore lose only the sums $2m+t$ and $2n-t$, respectively. Reflecting the first coordinate interchanges $F,G$ and negates $m$, so the same implication holds in reverse. In detail, $m\in V$ in both cases. For $d=9$ we have $n\in V$, so $`W\times(V\setminus\{n\})`$ and $`(V\setminus\{m\})\times W`$ are covered. For $d=10$ we have $n\in W$, so $W\times V$ and $`(V\setminus\{m\})\times(W\setminus\{n\})`$ are covered. Thus in the orientation $W\times V$ the only possible loss is a row, also after reflecting the first coordinate.

Both signs of the first two magnitudes are forced in both lists since $`14-2>10`$. At the third magnitude the four forced entries cannot serve as retained sums. Thus $`10-2>10-4`$ forces both signs again. At the last magnitude, if both signs were absent, use only the original orientation $W\times V$. At most one retained sum can be lost on row $n$. For $\lambda=1$ two such losses would require same-sign elements of $W$ separated by 28, exceeding their span 16. For $\lambda=3$ they would be separated by 84, exceeding the whole span. Since $`6-1>10-6`$, each list has at least one sign. Finally $`6-2>10-7`$ forces both signs in each list.

For $\lambda=3$, the 18 entries from $J,J$ and the 16 just forced contradict Lemma [5.2](twenty-by-nineteen.md#lem-modthree). For $\lambda=1$, their union gives $K$ in each direction. The remaining entries belong to $F,G$, hence are $2$ modulo four, even if a label repeats. The two vacancy classes have the asserted form by Lemma [6.2](#lem-complete4). If $A=22$, at least five of the nine matching queens use two labels of magnitude at most 16, since only four entries lie outside the prescribed copies of $K$. Their five distinct columns then have magnitude at most 16. Only $0,\pm2$ and possibly $m$ are available, a contradiction. Finally, each selected class retains a coordinate at least $A-2$ and one at most $-(A-2)$. The board diameter gives the stated bound. The parities of the centres give the last assertion. ∎

<a name="sec-chart4"></a>

## 6.5 The eight endpoint cells

Put $B=A-18$, $L=A+B=2A-18$. Denote the two extra pairs by $`E_D=\{e,f\}`$ and $`E_S=\{g,h\}`$, with multiplicity. The eight cells in $`Z_A^2`$ whose absolute coordinates are $A,B$ in either order are decisive. Both of their labels lie outside $K$.

<a name="lem-chart4"></a>

**Lemma 6.5.** Suppose the two extra pairs do not both agree, up to independent overall signs, with the same member of

<a name="eq-common4"></a>**(common)** *Common pairs of extra labels*

```math
\big\{\{18,-18\},\{L,-L\},\{18,L\},\{18,-L\}\big\}.
```

Then $`\vert m\vert =\vert n\vert \in\{A,B\}`$. After reflecting each axis whose deletion is negative, write $`m=n=t>0`$ and put

```math
u=\begin{cases}-18&t=A,\\18&t=B,\end{cases}
\qquad v=-L .
```

At least one row of the following table applies to the resulting extra pairs. Each star allows any entry of the required residue, including a repeated one.

| Family | $`E_D`$ | $`E_S`$ |
| --- | --- | --- |
| $\mathrm A$ | $`\{*,*\}`$ | $`\{u,v\}`$ |
| $\mathrm B$ | $`\{18,-18\}`$ | $`\{u,*\}`$ |
| $\mathrm C$ | $`\{L,-L\}`$ | $`\{v,*\}`$ |

**Proof.** Here is a direct truth table calculation for [`FourthChart`](../lean/Queen75/FourthChart.lean). Each deletion has five possible states, namely the four signed endpoints and a symbol for any other value. Intersect each extra pair with $`\{\pm18,\pm L\}`$, forgetting multiplicity. There are $1+4+6=11$ choices for each support. For each of the $5^2\cdot11^2$ tuples require

```math
\begin{aligned}
&x=m\quad\text{or}\quad y=n\\
&\quad\text{or}\quad y-x\in E_D\quad\text{or}\quad y+x\in E_S
\end{aligned}
```

at $(x,y)=(\pm A,\pm B),(\pm B,\pm A)$ with independent signs. Exactly 194 tuples pass. Of these, 90 satisfy [(common)](#eq-common4). In the remaining 104 the omissions have equal endpoint magnitude. Reflecting the first coordinate swaps the lists, and reflecting both negates both lists. After these operations, testing the rows in order gives 72, 16 and 16 tuples respectively. The calculation uses only the four distinct symbols $\pm18,\pm L$. The independent script [`four_audit.py`](../lean/tools/four_audit.py) regenerates this table and the earlier residue, matching and degree counts from their definitions. ∎

The common case allows arbitrary deletions. Its exclusion uses a separate bound on the possible complementary vacancies in Section [8](integer-inequalities.md#sec-dual). The three exceptional families will use the same charge inequality with the deletions prescribed.

---

[← The 20 by 19 rectangles](twenty-by-nineteen.md) · [Contents](README.md) · [The unequal split →](unequal-counts.md)
