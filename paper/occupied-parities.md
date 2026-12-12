# Fully occupied parity classes

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-profiles"></a>

Suppose that 38 queens dominate the board. Put $`x_i=\vert X_i\vert`$, $`y_j=\vert Y_j\vert`$, $`m=x_0+x_1`$ and $`n=y_0+y_1`$. Unless indicated otherwise, parity subscripts refer to the original coordinates $0,\ldots,74$. We use $`P(U)=\sum_{u\in U}u`$ and $`N(U)=\sum_{u\in U}u^2`$ with multiplicity. Let $`g_{ij}`$ count queens of column parity $i$ and row parity $j$, and $`g_c`$ those of colour $c$. Subscripts on colours are read modulo two. With $`b_0=38`$, $`b_1=37`$, we have

<a name="eq-prof-whole"></a>**(3.1)** *Total vacancy counts*

```math
m,n\ge 37,\qquad m+n\le78,
```

<a name="eq-prof-count"></a>**(3.2)** *Vacancy counts by parity*

```math
\begin{aligned}
x_i&\ge b_i-\sum_jg_{ij},\\
y_j&\ge b_j-\sum_i g_{ij},\\
x_i+y_j&\le 2g_{i+j}+2\quad(x_i y_j>0).
\end{aligned}
```

The last bound follows from Lemma [2.1](interpolation.md#lem-perimeter) applied to the two lists $`D_{i+j},S_{i+j}`$ on $`X_i\times Y_j`$.

We recall two consequences of [(2.2)](interpolation.md#eq-interpolation) from Section [2](interpolation.md#sec-tools). For $k$ queens covering a rectangle of side counts $a,b$ diagonally, equality $a+b=2k+2$ requires both counts even. Indeed the top coefficient is $`[t^{a-1}](1-t^2)^k=0`$. Each label list is then repetition-free by the perimeter bound. Also, when $a,b\ge2$ and $a+b\ge 2k+1$,

<a name="eq-prof-cov"></a>**(3.3)** *The mixed moment*

```math
k\sum uv=\Big(\sum u\Big)\Big(\sum v\Big)
```

for the supplying queens $(u,v)$. This is immediate for $k=1$. Otherwise in a tight rectangle remove one point from the longer axis, which has at least four points by tight parity. The resulting side sum is $2k+1$ and both counts are at least two. Take the even side first, say $a$. Centre the columns at their mean. In the order-one equation the row term vanishes by parity and the column term by centring. The label term gives $P(D)=P(S)$ since its coefficient is, up to sign, $\binom{k-1}{(a-2)/2}$. Thus the translated queen columns sum to zero. At order two use the test monomial $y$. Only the coefficient of $x^{a-1}$ in the degree $2k-2$ part of the product remains. The term using one label of each kind is even in $x$, and the other two coefficients are opposite, of magnitude $2\binom{k-2}{(a-2)/2}$. Hence $N(D)=N(S)$ in this frame, which gives [(3.3)](#eq-prof-cov).

## 3.1 The three fully occupied parity cases

Call a placement orthodox if a whole parity class is occupied on each axis. If $`x_i=0`$ and both $`y_j`$ are positive, summing the two bounds for $`x_{1-i}`$ in [(3.2)](#eq-prof-count) gives $2m+n\le80$, impossible. The same argument interchanges the axes.

<a name="lem-profile-orthodox"></a>

**Lemma 3.1.** No orthodox placement of 38 queens dominates the board.

**Proof.** Use centred coordinates $-37,\ldots,37$ throughout this proof, including for parity names, and write $D'=x-y=-d$, $S'=x+y=s$ for the two labels. The sum of the squares of all coordinates on one axis is $35150$, of which $16872$ comes from the even coordinates. For the labels of any list of queens,

```math
N(D')+N(S')=2\sum(x^2+y^2).
```

Define $`E_i=\{4j:\vert j\vert \le i\}`$ and $`O_i=\{\pm(4j+2):0\le j<18-i\}`$ for $0\le i\le18$.

### Both odd classes occupied

Each axis is a permutation of the odd coordinates. The two label sums vanish and their combined square sum is $73112$. For all even labels $u\equiv v\pmod{4}$ with $\vert u\vert +\vert v\vert \le72$, either $u\in D'$ or $v\in S'$, by considering the cell with these labels. Neither list contains $`E_{18}`$, since its remaining entry would be zero and omission of $2$ forces $`O_0`$ into the other list, costing $67488+62160$. Thus both contain zero. At the first missing sign of $4(k+1)$ in $D'$, we get $`E_k\subseteq D'`$ and $`E_{17-k}\subseteq S'`$. Similarly there is a $j$ with $`O_j\subseteq D'`$, $`O_{18-j}\subseteq S'`$ by taking the first missing sign among $2,6,\ldots,70$ (take $j=0$ if none is missing). These forced lengths are odd, sum to 72, and are at most 38. After interchanging lists they are 37 and 35, whence $j=k$. The single spare entry is zero and the other three sum to zero. For $0\le k\le17$, substitution gives

```math
\begin{aligned}
&73112-N(E_k)-N(O_k)\\
&\qquad {}-N(E_{17-k})-N(O_{18-k})\\
&\quad\in\{3944,10280,16040\}
\end{aligned}
```

whenever the result lies in $[0,3\cdot74^2]$. None equals $2(a^2+ab+b^2)$. Indeed a prime $p=5$ or $17$ dividing this form divides $a,b$ since $`\mathbb F_p^\times`$ has no element of order three. Each displayed candidate is divisible by one of those primes to exponent one.

### Even columns and odd rows occupied

Transposition covers the other orientation. Either a column $r$ is repeated, or we discard the unique queen $(r,t)$ in an odd column. Set $(\epsilon,u,T)=(0,1,r)$ or $(1,-1,t)$, respectively. For the retained queens the two label sums are $T,uT$, and the total square sum is $70300+2uT^2$. Put $`z_i=(-1)^i(2i+1)`$ for $i\ge0$. In each sign $\delta=\pm1$ we must have

```math
\begin{aligned}
&\delta z_i\in D'\quad\text{or}\quad \delta z_j\in S'\\
&\quad\text{or}\quad (\epsilon=1\ \text{and}\ \delta(z_i+z_j)=2r)\\
&\qquad (i+j\le36).
\end{aligned}
```

These pairs represent cells in odd columns and even rows. Split each list by the two residues $\delta\bmod4$. Each queen supplies opposite residues. The four lengths in order $`D'_+,S'_+,D'_-,S'_-`$ are $p+1,q+1,q+1,p+1$, with $p+q=36-\epsilon$. Indeed, if one length vanishes, so does its equal partner. Each surviving list must then contain the first 37 terms of its sign except possibly one, costing at least $67525-75^2$ apiece. In a list of length $k+1$ the first $k$ terms are forced, since missing index $`i<k`$ would require at least $37-i-\epsilon$ entries opposite it.

Here are the complete small arithmetic tests for the four remaining entries $a,b,c,d'$ in the indicated order. Put $`B=\sum_{i<p}z_i-\sum_{i<q}z_i`$ and $`E=2(\sum_{i<p}z_i^2+\sum_{i<q}z_i^2)`$. Require

```math
\begin{aligned}
&B+a+c=T,\qquad -B+b+d'=uT,\\
&E+a^2+b^2+c^2+(d')^2\\
&\qquad=70300+2uT^2.
\end{aligned}
```

For $\epsilon=0$, the two remaining pairs of indices are $(p,q)$ and $(q,p)$ in their respective signs. Up to exchanging directions this forces $`(a,c)=(z_p,-z_q)`$ or $`(a,d')=(z_p,-z_p)`$. For $\epsilon=1$ each pair has two additional neighbours obtained by increasing one index by one. Their label sums are $74,-74$ in some order, whereas the original sum has smaller magnitude. If $\vert r\vert =37$ the two original pairs each require a label, and the two surviving neighbours force the same direction in both signs. Otherwise both neighbours must be met in each sign, forcing

```math
\begin{gathered}
a=z_{p+i},\quad b=z_{q+i},\\
c=-z_{q+j},\quad d'=-z_{p+j},\\
i,j\in\{0,1\}.
\end{gathered}
```

To reproduce the arithmetic, run $p=0,\ldots,36-\epsilon$. In the same-direction test set $`T=B+z_p-z_q`$, $M=uT+B$, $`H=70300+2uT^2-E-z_p^2-z_q^2`$. The value $2H-M^2$ is negative, exceeds $(146-\vert M\vert )^2$, or is one of $3268,15364,4132$, all nonsquares. It should equal $(b-d')^2$ with $\vert b\vert ,\vert d'\vert \le73$. In the opposite-direction test $`E+2z_p^2+2(B+z_p)^2\ne70300`$. For the four prescribed entries, substituting $T=B+a+c$ always fails the square sum. These are the one-parameter tables in [`CrossArithmetic`](../lean/Queen75/CrossArithmetic.lean).

### Both even classes occupied

There are at least 36 even–even queens. At equality the two other queens have opposite mixed types, leaving a $37$ by $37$ rectangle for 36 queens, contrary to tight parity. Choose 37 even–even queens as a core.

First, even allowing the last queen's diagonals, the odd–odd cells cannot all be covered diagonally. In the cases needed here the last queen has at least one even coordinate, so labels $\pm74$ are absent and both lists contain zero by the corners. Take the largest $k,j$ with $`E_k\subseteq D'`$, $`E_j\subseteq S'`$. The first missing signs force $`O_k\subseteq S'`$, $`O_j\subseteq D'`$ by testing opposite label residues with absolute values summing to at most 74. The two lengths $37\pm2(k-j)$ force $k=j$. Both lists therefore contain $`E_k\cup O_k`$ plus one entry fixed by their sums. The two axis lists also contain all even coordinates plus one entry each. Cancelling these spare entries by the parallelogram identity gives $`N(E_k)+N(O_k)=33744`$, which fails for $0\le k\le18$.

If the last queen has just one odd coordinate, take this to be its column $r$. Repeat the argument for the core lists alone. Their entries have magnitude at most 72, so both contain zero by testing the two corners of each diagonal. The first missing signs $e=\pm4(k+1)$ and $f=\pm4(j+1)$ now force the opposite blocks with at most one exception, since the column $r$ may supply a cell. Thus $`D'\sqcup\{2r-f\}`$ and $`S'\sqcup\{2r-e\}`$ contain the same 37-entry reference as before. The core column sum is zero, so $P(D')+P(S')=0$. If both sums vanish, deleting the adjoined entries recovers the reference in both directions, giving the impossible diagonal cover. Otherwise $-e\in D'$ and $-f\in S'$, since two missing signs force the entire opposite reference. These must be the spare entries, so $P(D')+2r-f=-e$ and $P(S')+2r-e=-f$, forcing $r=0$.

It remains to treat an odd–odd last queen. Reflect and transpose so its half-labels $(D'/2,S'/2)=(e,f)$ have $`e>0`$ odd, $f\ge0$ even and $e+f\le37$. The core axes now permute all even coordinates. Write $U,T$ for its even and odd difference half-labels, $V,W$ for its odd and even sum half-labels. Put $L=\vert U\vert -1$, $K=35-L$. The corresponding lengths are $L+1,K+1,K+1,L+1$, since the two half-labels of each queen have the same parity. The odd half-labels sum to an even integer in each direction, so $L$ is even. We have

<a name="eq-profile-core"></a>**(3.4)** *Sums and square sums of the four lists*

```math
\begin{gathered}
P(U)+P(T)=P(V)+P(W)=0,\\
N(U)+N(T)+N(V)+N(W)=16872 .
\end{gathered}
```

The pairs of lists to test are $(U,V)$ and $`(T^+,W^+)=(T\sqcup\{e\},W\sqcup\{f\})`$. In either pair, missing values $a,b$ of the prescribed parities with $\vert a\vert +\vert b\vert \le37$ must satisfy $\vert a-e\vert =\vert b-f\vert$. This is precisely the row or column exception at the last queen.

Let $`I_J=\{-J,-J+2,\ldots,J\}`$ for $J\ge0$ and $`I_J=\varnothing`$ otherwise. Each list of reference radius $J=L$ or $K$ contains $`I_{J-2}`$, since a missing interior point would force $`I_{39-J}`$ into the opposite list with at most two exceptions, exceeding its capacity $37-J$. If $J\ge33$, the two such interiors cost at least $`2\cdot10912-37^2>16872`$ even after removing the extra label. Thus $4\le L\le32$. For a missing endpoint $\pm J$, the opposite list of radius $J'=35-J$ omits at least two values of $`I_{J'+2}`$ if unaugmented and at least one if augmented. All omissions belong to $`\{\pm J',\pm(J'+2)\}`$ and have the same distance from the opposite exceptional label. There are at most two. If its midpoint is positive, a pair of omissions has midpoint and distance $1,J'+1$ in some order. In particular, on a side whose own exceptional label is positive, both signs of its endpoint cannot be missing, since they would have different distances to that label and a common opposite omission. Thus when a side's exceptional label is positive, its augmented list contains all but at most one reference entry. Removing the extra occurrence leaves a core list differing in at most two entries, even with multiplicity. For an unaugmented list with this positivity property at most one entry changes.

The excess over the four references is

```math
\begin{aligned}
G&=16872-2N(I_L)-2N(I_K)\\
&=-148(2a^2-39a+133),\\
a&=L/2+1.
\end{aligned}
```

It is nonzero. A single core list cannot account for $G$ by changing at most two entries at fixed sum. The change would be $2(g^2-h^2)$ for half-differences $0\le g,h\le36$. Squares in this interval are distinct modulo 74, by reduction modulo 37 and parity. This also explains why multiplicities matter.

If $`f>0`$ and either $U$ or $V$ misses an endpoint, the two-hole rule forces omissions on both sides. It gives $P(U)=-2e$, $P(V)=-2f$ and $f=K+1$, since $f$ is even. The missing endpoint in $U$ is at distance one from $e$, so $e=L+1$ by the same rule. Write $H=\max(e,f)\ge19$, $h=37-H$. In the augmented pair the side with extra $H$ has radius $h-1$ and core sum $2H$. It must omit an endpoint since $H$ is outside its reference. The replacement is at most 36, so the omission is $-(h-1)$, at distance 36. The opposite side of radius $H-1$ then has just one hole $h-36$ in $`I_{H+1}`$. Its sum $3h$ must equal $36-h$, whence $h=9$ and $H=28$. The proposed hole is $-27$. The replacement bound $-(h-1)+2H\le36$ fails.

If $`f>0`$ and $U,V$ are complete, $T,W$ have zero sum. Each differs from its reference in at most two entries, so both energies must change. Each augmented list then misses an endpoint and its extra label lies in the reference. A single hole in the enlarged interval is the negative of the extra label by the sum, forcing that label to equal the radius. Two holes force the extra to be 1. Thus $f=L$ and the common distance is $2L$. Either $e=K$ and $2L=2K$, impossible, or $e=1$ and $2L=K+1$, giving $L=12$. Now $`G=6216>4\cdot36^2`$.

Finally suppose $f=0$. Any omission at $\pm K$ in $V$ would give two holes on the $U$ side at distance $K$ from $e$, whereas the only possible distances are 1 and $L+1$. Thus $`V=I_K`$. The list $U$ is $`I_L`$ or replaces a single endpoint $m$ with $m+P(U)$, where $\vert m-e\vert =K+2$ and $P(U)\ne0$. In particular the proposed simultaneous replacement of both endpoints is excluded by the common opposite hole, independently of the value of $P(U)$. Equation [(3.4)](#eq-profile-core) modulo eight gives $P(U)\equiv L\pmod{4}$ since $z^2\equiv2z\pmod8$ for even $z$.

If $T^+$ contains $`I_K`$, then $W^+$ contains $`I_L`$ too. Otherwise the opposite hole in $T^+$ is a single $w=\pm(K+2)$, since two such holes would have midpoint zero. Hence $e-P(U)=-w$ and $\vert w-e\vert =L$, contradicting $P(U)\equiv L\pmod{4}$ as $e$ is odd. Now $`N(W)=N(I_L)`$. Either $G=0$ or the two replacements in $U,T$ have old entries $m,e$ at distance $K+2$. If instead $T^+$ misses $n=\pm K$, the holes in $W^+$ form a pair $\pm w$, since a single hole would be zero. Consequently $`\vert n-e\vert =w\in\{L,L+2\}`$ and $`N(W)-N(I_L)=2((L+2)^2-w^2)`$, by removing the holes from $`I_{L+2}`$ and restoring one zero. For $w=L$, $P(U)=0$ is impossible. Indeed the reverse test gives a single hole $-e$ at distance $L$ (contrary to the congruence), or two holes at distance 1 or $K+1$ (contrary to even $L$ and $4\mid L$ in the latter case, where $L=18$). When $P(U)\ne0$ we have

```math
e\in\{37,|L-K-2|\}\cap\{35,|L-K|\},
```

from $\vert m-e\vert =K+2$, $\vert n-e\vert =L$ and $L+K=35$. Hence $L=18$ and then $`G=8436>3\cdot36^2+2(20^2-18^2)`$. For $w=L+2$ the energy of $W$ is unchanged. Either $T$ alone must supply $G$ at fixed sum, or $`e\in\{37,\vert L-K-2\vert \}\cap\{37,\vert K-L-2\vert \}`$. As $L-K$ is odd, this forces $e=37$, $m=L$, $n=K$. In the latter case $U,T$ each replace one entry. In both outstanding two-entry cases the new difference $p$ satisfies

```math
p^2=2G+\Delta^2,\qquad
\Delta\in\{K+2,L-K\}.
```

For $a=3,\ldots,17$ neither value is a square with $\vert p\vert \le72$, as checked by direct substitution in [`AZero`](../lean/Queen75/AZero.lean). In this argument [`AHoles`](../lean/Queen75/AHoles.lean) proves the common-omission rule, [`AChanges`](../lean/Queen75/AChanges.lean) accounts for replacements with multiplicity, and [`APos`](../lean/Queen75/APos.lean) and [`AZero`](../lean/Queen75/AZero.lean) treat the two cases for $f$. The board-level combination is in [`FirstReduction`](../lean/Queen75/FirstReduction.lean). ∎

---

[← Diagonal covers and interpolation](interpolation.md) · [Contents](README.md) · [Reflection and colour balance →](colour-balance.md)
