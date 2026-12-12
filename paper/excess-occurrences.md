# The common square and two excess occurrences

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-middle"></a>

Here we exclude five profiles. Three contain a $20\times20$ vacancy rectangle. In the other two, the number of vacant lines is $76$, so the $76$ queen coordinates have just two occurrences in excess of the number of occupied lines. The way these two occurrences split between the axes will be decisive. Throughout, an equality of lists means equality up to permutation. We write $`L_r=\sum_{\ell\in L}\ell^r`$ for a power sum and $\pm P$ for the two signed copies of a list of magnitudes $P$.

## 4.1 A common square and two cross rectangles

<a name="prop-middle-double"></a>

**Proposition 4.1.** A dominating placement of size $38$ cannot have a vacancy class of size $20$ on each axis.

**Proof.** By Lemmas [3.2](colour-balance.md#lem-profile-reflect) and [3.3](colour-balance.md#lem-profile-radii), after centring the two large classes they are the same set $Z=\pm P$, and the two lists of labels on their product coincide with $`K=\{0\}\cup(\pm Q)`$. Here $\vert P\vert =10$, $\vert Q\vert =9$ and there are $88$ possibilities for $(P,Q)$. Write $T,R$ for the other column and row classes in these coordinates. Each has size at least $17$. The lists $K,K$ cover $T\times R$ as well. The other colour has two lists $D,S$, each of length $19$, covering $T\times Z$ and $Z\times R$. The coordinates of $Z$ have one parity and those of both $T,R$ the other. All board coordinates lie in $I=[-55,55]\cap\mathbb{Z}$, since the centres are at most $18$ from the board centre.

### Bounding the possible vacant coordinates

Let $M$ be the largest magnitude in $T\cup R$, transposing if necessary so that $T$ attains it. Transposition negates the difference labels and preserves the sum labels. We have $16\le M\le55$ by parity and size. For each $z\in P$, $z+M\le74$ since both signs of $z$ occur. Put $`Q_0=Q\cup\{0\}`$ and define

```math
C_M=\{\,|M-k|: k\in Q_0,\ |M-k|\le M\,\}.
```

For each nonnegative integer $b$, let $`n_M(b)`$ count the elements $`r\in C_M`$ for which at least one of $\vert b-r\vert$ and $b+r$ lies in $`Q_0`$. Set

```math
\begin{aligned}
B_M=\{\,0\le b\le M:{}& b\equiv M\pmod{2},\\
& n_M(b)\ge9\,\}.
\end{aligned}
```

For every $r\in R$ the cell at the extremal column forces either $M-\vert r\vert$ or $M+\vert r\vert$ into $`Q_0`$. Thus $`R\subseteq\pm C_M`$. The $17$ distinct positions in $R$ give at least nine distinct magnitudes, so the same test for every $t\in T$ gives $`T\subseteq\pm B_M`$. We retain only cases with $`\vert C_M\vert ,\vert B_M\vert \ge9`$ and at least $17$ entries of $`\pm B_M`$ in $[M-74,M]$. For this last count one may negate $T$ if it attains $-M$. Counting zero twice in a signed list only weakens the test. Neither small class has been assumed symmetric.

### An inequality from the cross rectangles

For a function $f$ on magnitudes put $`f[L]=\sum_{\ell\in L}f(\vert \ell\vert )`$. Give nonnegative integral weights $`w_{bz}`$ to finitely many pairs $b\ge0$, $z\in P$, and put

```math
\begin{aligned}
w(b)&=\sum_z w_{bz},\\
B(l)&=\sum_{\substack{b,z\\ l\in\{|b-z|,b+z\}}}w_{bz}.
\end{aligned}
```

Fix such a pair. Each column of $T$ of magnitude $b$ requires both cells at rows $\pm z$ to be covered. A signed label in a fixed direction can cover at most one of these cells over all such columns. Indeed, two different cells on the same diagonal would require $b=z$, contrary to parity. There are at most as many hits as entries of $D,S$ with magnitude $\vert b-z\vert$ or $b+z$. The same estimate applies to the other rectangle. Adding the bounds, dividing by two and weighting gives

```math
w[T]+w[R]\le B[D]+B[S].
```

### Charging the queens

Choose integer functions $f,u$ with $0\le f\le F$, and a constant $c$. For $0\le x\le y\le55$ with $x,y\notin P$, consider the inequalities

```math
\begin{aligned}
&u(y-x)+u(y+x)\le f(x)+f(y),\\
&B(y-x)+B(y+x)-2c\\
&\qquad\le f(x)+f(y).
\end{aligned}
```

Impose the first inequality when $`y-x,y+x\in Q_0`$ and the second when $x\not\equiv y\pmod{2}$. The ordered coordinate magnitudes of a queen avoid $P$ and its label magnitudes are $y-x,y+x$ in some order. Thus the first inequality applies to the first colour, and the second to the other colour. In summing the right sides over queens we can count each occupied line once, plus $\vert T\vert -17$ extra column occurrences and $\vert R\vert -17$ extra row occurrences, each of weight at most $F$. Nonnegativity allows us to extend the board intervals to $I$. The cross-rectangle inequality now gives

```math
\begin{aligned}
&2u[K]+2f[Z]\\
&\quad{}+(f+w)[T]+(f+w)[R]\\
&\quad\le 2f[I]+38c\\
&\qquad{}+(|T|+|R|-34)F.
\end{aligned}
```

For $h\ge F$ put $`\delta_h(b)=\max(0,h-f(b)-w(b))`$. If a list $L$ contains $T$, then

```math
(f+w)[T]\ \ge\ 17h+(|T|-17)F-\delta_h[L].
```

This uses distinctness of $T$ and remains valid with repetitions in $L$. Applying the same argument to $R$ yields the necessary inequality

<a name="eq-middle-dual"></a>**(4.1)** *A necessary inequality for the cross rectangles*

```math
\begin{aligned}
&2u[K]+2f[Z]+17(h+k)\\
&\quad{}-\delta_h[L]-\delta_k[N]\le 2f[I]+38c
\end{aligned}
```

for $h,k\ge F$, $`\pm B_M\subseteq L`$ and $`\pm C_M\subseteq N`$.

The preceding tests on $M$, including its parity opposite to $P$, leave $712$ triples $(P,Q,M)$ over $80$ of the $88$ pairs. The $221$ witnesses in [`DoubleData00`](../lean/Queen75/DoubleData00.lean) through [`DoubleData15`](../lean/Queen75/DoubleData15.lean) give strict violations of [(4.1)](#eq-middle-dual), with least surplus $236416$. A witness may serve several values of $M$. The predicate [`covered`](../lean/Queen75/DoubleCheck.lean) in [`DoubleCheck`](../lean/Queen75/DoubleCheck.lean) verifies the two list inclusions for some witness at every retained $M$, and [`DoubleTable`](../lean/Queen75/DoubleTable.lean) joins all $88$ results. The pointwise checks may replace $B(l)-c$ by a supplied upper bound, itself checked for $0\le l\le110$. This proves the proposition. ∎

<a name="sec-middle-rect"></a>

## 4.2 Two excess column occurrences

<a name="prop-middle-rect"></a>

**Proposition 4.2.** The profile $((20,19),(19,18))$ is impossible.

**Proof.** Measure both coordinates from the board centre. Then subtract from each column the mean $a$ of the class of size $20$. Write $X,T$ for the two column classes and $Y,R$ for the two row classes, in decreasing order of size. Let $i,j$ be the original parities of $X,Y$. By Lemma [3.2](colour-balance.md#lem-profile-reflect), $a$ is integral, $\vert a\vert \le18$, $X=-X$, and the covers with lists of length $19$ are

```math
\begin{array}{c|cc}
&Y&R\\ \hline
X &(H,H)&(J,K)\\
T &(J,K)&(H,H)
\end{array}
```

The entries of $H$ are distinct by the perimeter bound on $X\times Y$. Use the scalar notation

```math
\begin{aligned}
&A=T_1,\quad S=Y_1,\quad B=R_1,\quad D=H_1,\\
&J_1=V-U,\quad K_1=V+U,\quad C=D-S.
\end{aligned}
```

Here $U,V$ are the coordinate sums of the second colour. The corresponding sums of the first colour are $0,D$. Let $p,q$ be the two extra column occurrences measured from the board centre, allowing $p=q$. The rows have no repetitions. Consequently

<a name="eq-middle-sums"></a>**(4.2)** *Coordinate sums*

```math
\begin{aligned}
S+B+D+V&=0,\\
p+q&=77a+A+U,\\
|p|,|q|&\le37.
\end{aligned}
```

The parities give $D-V+U$ odd and $U\equiv j\pmod{2}$, the latter by the row sum. Also $`19H_2-D^2\equiv0\pmod{4}`$, by summing the squared pairwise differences in $H$.

### The discrepancy

We have $`0<\vert C\vert \le37`$. To see this, put $m=\max X$, $l=\min Y$, $b=\max Y$. If $`b-l<2m`$, select one of $y-m,y+m$ in $H$ for each $y\in Y$. These $19$ choices are distinct and exhaust $H$. At row $l$, only the lower group can cover the $18$ interior columns of $X$. Each entry covers at most two, so that group has at least nine members. The upper group satisfies the same bound at $b$, giving $C=\pm m$.

If $b-l\ge2m$, each extreme row requires ten labels, lying respectively in $l+X$ and $b+X$. The two sets meet in at most one point, so $b-l=2m$ and every label touches an extreme row. At column $m$ each $y$ therefore satisfies $y-(l+m)\in X$ by considering $y\pm m$. Thus $Y-(l+m)$ omits just one element $h$ of $X$. Substitution into the order-two equation on $X\times Y$,

```math
19(X_2-Y_2)+S^2=20C^2,
```

gives $C^2=h^2$. Symmetry and even cardinality exclude $0\in X$, and $X\subseteq[-37,37]$. This proves the assertion in both cases.

### Interpolation notation

Write $`XY_{ri}`$ for the left side of [(2.2)](interpolation.md#eq-interpolation) on $X\times Y$ at order $r$ and horizontal multiplier degree $i$. The vertical degree is $\vert X\vert +\vert Y\vert +r-2-2\vert H\vert -i$. Use the same notation on the other products and write $`F_{ri}`$ for the full product, whose two lists are $H\sqcup J,H\sqcup K$. In this notation the equation just used is $`XY_{21}=0`$. Scalar multiples of individual rows will make no difference.

### The case $U=0$

Reflecting $X$ exchanges $J,K$ on $X\times R$. Their first sums agree. Comparing the two tests at orders $r=2,\ldots,19$ with horizontal multiplier degree zero now shows by induction that all their elementary symmetric functions agree. The coefficients of the differences are

```math
\begin{aligned}
[z^{19}]\big(& (1-z)^{19-r}(1+z)^{19}\\
&{}-(1-z)^{19}(1+z)^{19-r}\big)\ne0
\end{aligned}
```

by binomial expansion for these $18$ values. Hence $J=K$.

If $0\in T$, the zero column gives $J=Y$ and $`H=R\sqcup\{e\}`$. For clarity, translate the rows and labels temporarily by $-S/19$, so that $`Y_1=0`$ and $`H_1=C`$ in this computation. Set $`x=X_2`$, $`t=T_2+A^2`$, $`y=Y_2`$, $`h=H_2`$, and take $e$ in the same translated frame. The rows $`XY_{21},TY_{20},F_{20}`$ give

```math
\begin{aligned}
&19x=20C^2+19y,\qquad t=y,\\
&703(x+t)+20C^2=760(h+y).
\end{aligned}
```

The three cubic rows $`XY_{31},TY_{30},F_{30}`$ are linear in $`H_3,Y_3`$. The second gives $`Y_3=0`$. In this frame the preceding equations and $`XY_{31}`$ now give

```math
\begin{aligned}
H_2&=C^2+17y/20,\\
H_3&=-557C^3/361+153Cy/380 .
\end{aligned}
```

Substitution into the third cubic row gives $C(19y-120C^2)=0$ (the terms in $e$ cancel). Thus, returning to the original row origin,

```math
\begin{aligned}
19X_2&=140C^2,\\
19Y_2&=S^2+120C^2,\\
19H_2&=D^2+120C^2 .
\end{aligned}
```

Here $X$ is odd because $0\in T$, hence $C$ is odd. Since $19\mid C$ and $\vert C\vert \le37$, $\vert C\vert =19$. Measured from $S/19$, the squared sums of $Y,H$ are therefore $2280,2299$. The two queen row energies are bounded by the corresponding label energies, by the parallelogram identity. Together with $J=Y$ and $R\subset H$ this bounds the squared sum of all $75$ rows about $S/19$ by $2(2280+2299)=9158$, below its minimum $35150$.

If $0\notin T$, let $`T^*=T\cup(-T)`$. The equal label lists preserve both covers under this extension. The perimeter bound on $`T^*\times Y`$ and the even cardinality of $`T^*`$ give $`\vert T^*\vert =20`$, so $`T^*=T\sqcup\{-A\}`$ with $A\in T$. They also imply that $J$ has $19$ distinct entries. From $\vert A\vert \le55$ and [(4.2)](#eq-middle-sums), $\vert a\vert \le1$. Since $j=0$, the rows of $Y$ are odd in our frame. If $i=0$, the original columns of $T$ are odd, so $\vert t\vert \le37$ for $t\in T$. If $i=1$, the counts $`g_{00}=g_{01}=10`$, $`g_{10}=g_{11}=9`$ follow from the row counts and $19$ to $21$ occurrences in even columns. The first colour then has nine odd columns counted with multiplicity, so $19(37+a)$ is odd and $a=0$. Again $`T^*\subseteq [-37,37]`$. Both label lists lie in $[-75,75]$. The four covers satisfy Lemma [3.8](nine-profiles.md#lem-profile-forty) after ordering the column classes by parity. If $X$ is odd, interchange the two column classes and also $H,J$. The row sum is unchanged and

```math
X_2+(T^*)_2+Y_2+R_2+H_2+J_2\ge70300.
```

Indeed $`H_2+J_2`$ is the total queen coordinate energy, and adjoining the reflected column only increases the sum. This invokes the lemma on abstract lists. No vacancy on the actual board is inferred for the added column.

### Alignment when $U\ne0$

The following small linear algebra calculation isolates the possible row means. Put

```math
\begin{aligned}
f&=19B-18D,\\
g&=19B-18V,\\
l&=19B+18D-36S.
\end{aligned}
```

The equations imply

<a name="eq-middle-factors"></a>**(4.3)** *Vanishing products*

```math
\begin{aligned}
&Ufgl=0,\\
&Ug\big((A-U)^2-(V-S)^2\big)=0.
\end{aligned}
```

For $g=0$ two further consequences are

```math
\begin{aligned}
0={}&U\big(1009D^2-2664DS+612DV\\
&\quad{}+323H_2-380K_2+2664SV\\
&\quad{}+380U^2+40UV-1618V^2\big),\\
0={}&Uf(D-V)\big(19A^2-2AU\\
&\quad{}+U^2-19(V-S)^2\big).
\end{aligned}
```

For $l=0$ and $A=U+\epsilon(V-S)$, $\epsilon=\pm1$, one obtains

```math
\begin{aligned}
&Uf(D-S)(D-\epsilon U-V)\\
&\quad{}\cdot(D-2S+\epsilon U+V)=0.
\end{aligned}
```

Here are reproducible row operations for these assertions and the two calculations below. We use three sets of interpolation rows.

```math
\begin{aligned}
\mathcal Q&=\{XY_{21},XR_{20},TY_{20},F_{20}\},\\
\mathcal C&=\{XR_{30},XR_{31},TY_{31},F_{31},\\
&\qquad TR_{30},TY_{30},XY_{31}\},\\
\mathcal P&=\mathcal Q\cup\mathcal C\cup\{XR_{42},TR_{41},TY_{41}\}.
\end{aligned}
```

Express each row in power sums of the seven lists, taking $`X_1=X_3=0`$. Add power sums on concatenation. After the indicated substitutions, give each power sum weight equal to its order. For a target of weight $w$, multiply each row of order $r\le w$ by every monomial of weight $w-r$ in the remaining variables. Use the coefficient vectors of these products as rows over $\mathbb Q$. The final column gives the number of rows and the rank, in that order. The ranks are unchanged by adjoining the asserted polynomials as further rows. In the first four tests the first-order variables start as $A,B,S,D,U,V$. Eliminate $B$ when $g=0$ or $l=0$, and $A$ when specified. Use the power sums of orders two through four of $X,T,Y,R,H,J,K$, omitting $`X_3`$. Substitute in both the source and the target before forming products with monomials in the remaining variables. In the last test $`h=H_2`$ is the sole independent variable of weight two.

| Case | Source | $w$ | Rows, rank |
| --- | --- | ---: | ---: |
| None, for [(4.3)](#eq-middle-factors) | $\mathcal P$ | 4 | 157, 151 |
| $g=0$, first identity | $\mathcal Q\cup\mathcal C$ | 3 | 27, 27 |
| $g=0$, second identity | $\mathcal P$ | 5 | 473, 405 |
| $l=0$, either sign | $\mathcal P$ | 5 | 347, 287 |
| Aligned, for [(4.4)](#eq-middle-cubics) | $\mathcal Q\cup\mathcal C$ | 3 | 19, 19 |
| Aligned, for [(4.5)](#eq-middle-quartic) | $\mathcal P'$ | 4 | 25, 25 |

The modules [`Rect39Factors`](../lean/Queen75/Rect39Factors.lean), [`Rect39Residual`](../lean/Queen75/Rect39Residual.lean) and [`Rect39Branches`](../lean/Queen75/Rect39Branches.lean) give exact polynomial identities for the first four tests. The weight-five tests simply retain factors that can be cancelled under the branch hypotheses.

Suppose $f\ne0$. If $g=0$, divide the first special identity by $U$ and reduce modulo four. Since $`3H_2\equiv D^2\pmod{4}`$, this gives $2(D^2-V^2)\equiv0\pmod{4}$, so $D,V$ have the same parity and $U$ is odd. Also $D\ne V$. The last factor in the second identity reduces to $A^2+1+(V-S)^2$ modulo four, which cannot vanish. We must therefore have $g\ne0$, $l=0$ and one of the two indicated signs by [(4.3)](#eq-middle-factors). The two final factors in the identity for $l=0$ are odd and $D-S\ne0$, again impossible.

Hence $B=18t$, $D=19t$ for some integer $t$. If $D=V$ then [(4.2)](#eq-middle-sums) gives $C=75t$, excluded by $`0<\vert C\vert \le37`$. Thus $g\ne0$. Reflecting columns if necessary, arrange $A=U+V-S$ by [(4.3)](#eq-middle-factors). This reflection changes the signs of $A,U,a,p,q$ and exchanges $J,K$.

### Second moments and the final scalar check

Subtract $t$ from the rows and all labels, reusing the same symbols for the translated data. Now

```math
\begin{aligned}
&B=D=0,\qquad S=-C,\\
&V=A-C-U=C-75t\ne0,
\end{aligned}
```

where the second expression for $V$ follows from row accounting. These are the aligned substitutions in the table, with independent first-order variables $A,C,U$. The two cubic consequences are

<a name="eq-middle-cubics"></a>**(4.4)** *Two cubic relations*

```math
\begin{aligned}
0&=U\big(20(A-C)^2+17H_2-20K_2\big),\\
0&=V\big(-6184A^2+380AC-6850C^2\\
&\qquad{}+190H_2+190K_2+703R_2\big).
\end{aligned}
```

Cancel $U,V$ and solve with $\mathcal Q$. Writing $`h=H_2`$, we get

```math
\begin{aligned}
380X_2&=3600A^2+4000C^2-190h,\\
380T_2&=3620A^2+3600C^2-190h,\\
380Y_2&=3600A^2+3620C^2-190h,\\
380R_2&=3240A^2+3600C^2-190h,\\
380J_2&=380(A-C-2U)^2+323h,\\
380K_2&=380(A-C)^2+323h .
\end{aligned}
```

Finally substitute these expressions in

```math
\begin{aligned}
\mathcal P'=\{&XY_{31},TR_{30},XR_{30},\\
&XR_{31},TY_{31},F_{30},\\
&XY_{41},XY_{43},TR_{40},XR_{41},\\
&TY_{40},F_{40},F_{42}\}.
\end{aligned}
```

The last test in the table multiplies the six cubic rows by $A,C,U$ and uses the seven quartic rows unchanged. It yields

<a name="eq-middle-quartic"></a>**(4.5)** *The quartic factorization*

```math
\begin{aligned}
&\big(19h-120(A-C)^2\big)\\
&\quad{}\cdot\big(19h-120(A+C)^2\big)=0 .
\end{aligned}
```

Thus $A=19d\pm C$, $h=2280d^2$ for an integer $d\ne0$ by primality of $19$ and distinctness of $H$. These are moment constraints only.

Adding the vacancy and queen energies, using the two extra coordinates with their full multiplicities, gives

```math
\begin{aligned}
E&=X_2+T_2+Y_2+R_2+H_2\\
&\quad{}+(J_2+K_2)/2\\
&=37A^2+39C^2-342d^2\\
&\quad{}+U^2+(C-75t)^2\\
&=70300+75(a^2+t^2)\\
&\quad{}+(p-a)^2+(q-a)^2.
\end{aligned}
```

Use $342d^2\le2A^2+2C^2$ and the identity

```math
\begin{aligned}
&39C^2+(C-75t)^2\\
&\quad=15C^2+(5C-15t)^2+5400t^2.
\end{aligned}
```

Since $\vert a\vert \le18$, $\vert p-a\vert ,\vert q-a\vert \le55$, it follows that $35A^2+5325t^2\le100650$, so $\vert A\vert \le53$, $\vert t\vert \le4$ and $\vert d\vert \le4$. Simultaneous sign reversal lets us take $`d>0`$.

For $1\le d\le4$, $-37\le C\le37$, $-4\le t\le4$ and both choices of $A$, put $U=A-2C+75t$. Let $s=77a+A+U=p+q$. Since $\vert s\vert \le74$, try only $\lfloor-(A+U)/77\rfloor$ and the next integer for $a$. Compute $E$ from its second expression and set

```math
\begin{aligned}
\Delta&=2\big(E-70300-75(a^2+t^2)\big)\\
&\quad{}-(s-2a)^2\\
&=(p-q)^2.
\end{aligned}
```

Of the $10800$ tests, counting repeated choices, $18$ satisfy both $\vert s\vert \le74$ and $0\le\Delta\le(74-\vert s\vert )^2$. None has $\Delta$ in $`\{j^2:0\le j\le74\}`$. These are precisely the rejections of [`Rect39Check`](../lean/Queen75/Rect39Check.lean). The argument also allows the two extra occurrences to lie in one column. ∎

## 4.3 One excess occurrence on each axis

<a name="prop-middle-equal"></a>

**Proposition 4.3.** The profile $((19,19),(19,19))$ is impossible.

**Proof.** Return to $0,\ldots,74$, with $`X_i,Y_j`$ again denoting the parity classes. The occupancy bounds and colour totals give, up to transposition,

```math
(g_{ij})=\begin{pmatrix}10&9\\10&9\end{pmatrix}.
```

Indeed each of the even column and row counts lies between $19$ and $20$, and adding these counts gives $`2g_{00}+19`$. The repeated column is odd and the repeated row even. The key is to use the same odd vacant rows $`Y_1`$ twice, once for each column class.

### A common completion

We use the local geometric arguments of Section [6](equal-counts.md#sec-four), specifying here how their hypotheses are met with two repeated lines. For either $i=0,1$, split $`X_i,Y_1`$ into classes modulo four. Choose the larger parts, of sizes $x,y$ and residues $a,b$. For the colour $i+1$ modulo two let $d,s$ count the entries of residues $b-a,b+a$ in its two lists. The selected parity pair has nine queens, the complementary pair ten. The complementary product is $`X_{1-i}\times Y_0`$, also when $i=1$. We use just the local nonemptiness and coefficient tests of Lemma [6.1](equal-counts.md#lem-split4). Changing $(a,b)$ to $(a+1,b+1)$ leaves the difference residue unchanged and switches the sum residue, giving complementary counts $(d,19-s)$ and $(19-d,s)$. Each pair must supply at least $(38-4)/2=17$ entries by adding the perimeter bounds on its opposite rectangles. Thus $\vert d-s\vert \le2$, and $d+s$ is even because the complementary pair has ten queens. The unequal possibilities $(9,11),(11,9)$ would give a pair of lengths $8,9$ in one order on the complementary product. Each of the two opposite rectangles using this pair has side sum at most $18$, since $(1-z^2)^8(1\pm z)$ has no zero coefficient in degrees $0$ through $17$. Their side sums add to $38$. Thus $x=y=10$ and $`d=s\in\{9,10\}`$.

Apply the completion argument of Lemma [6.2](equal-counts.md#lem-complete4). The centre $`p_i`$ of the ten columns has parity $i$, and the centre $q$ of the ten rows is odd. Both applications use the unique ten-element residue class $Y^+$ of the same set $`Y_1`$, so $q=P(Y^+)/10$ in both. The mean of all nineteen rows need not equal $q$. In centred coordinates there are integers $`d_i,e`$ such that

<a name="eq-middle-completion"></a>**(4.6)** *Completion of a translated list*

```math
\{d_i\}\sqcup(X_i-p_i)=\{e\}\sqcup(Y_1-q)
```

as symmetric multisets. In fact the major and completed minor parts on the two axes agree in the same or the opposite order. In the central case both minor parts are the common nine-label set and one adds a second zero to each. In all cases symmetry fixes the added row entry as $`e=-\sum_{y\in Y_1}(y-q)`$. This proves that all three completions agree even before the central case is excluded.

### An obstruction modulo three

For any integral change of origin, colour one has at most $33$ entries divisible by three among its two lists. To prove this, suppose it has at least $34$. No vacancy coordinate is zero modulo three, since fixing one would require at least $19-13=6$ nonzero labels on the opposite axis. The two colours together have at most $38+26=64$ zero entries. Indeed a queen with two such entries must have row zero modulo three, and the $37$ distinct occupied rows give at most $25$ such rows, plus one repetition.

For colour zero let $`p_r,q_r`$ be the two label counts in residue $r$ and let $`c_u,r_v`$ count columns and rows in nonzero residues on one of its products. The four inequalities for $`u,v\in\{1,2\}`$

```math
c_u+r_v\le p_{v-u}+q_{v+u}+2
```

give $`38\le 2p_0-q_0+23`$ and $`38\le 2q_0-p_0+23`$. Since $`p_0+q_0\le30`$, we get $`p_0=q_0=15`$ and equality throughout. For $6\le x,y\le13$, $0\le j\le4$ and $x+y=17+j$, binomial expansion shows that

```math
[z^{x-1}](1-z)^{15}(1+z)^j=0\quad\Longrightarrow\quad x=y .
```

Interchanging the two exponents preserves the zero test. Applying it to $(u,v)=(1,1),(1,2)$ forces $`r_1=c_1=r_2`$, contradicting $`r_1+r_2=19`$. This is the equality case needed in [`Eq19NoThree`](../lean/Queen75/Eq19NoThree.lean).

### Transfer of the label constraints

For $`X_0\times Y_1`$ the nine matching queens have distinct columns and rows, since both repeated lines have the opposite parities. Thus the occupancy argument in Lemma [6.3](equal-counts.md#lem-paired4) still excludes the central case. The paired-square tests there and the proof of Proposition [6.4](equal-counts.md#prop-band4) through the forcing of the short labels apply to this product. More explicitly, the largest endpoint $38$ would require span at least $74$ among odd rows. At endpoint $20$ at most two matching coordinates on either axis have magnitude at most $19$, whereas the two covers together require at least $35$ of the $38$ entries to have magnitude at most $39$. At least five matching queens would each require a larger label. The eight triples with positive labels $12,24,36,48$ force at least $34$ entries divisible by three, excluded above. Hence for some $2\le n\le9$ the common completion is

```math
Z=\{\pm(2n+2j):0\le j\le9\}.
```

For $`X_1\times Y_1`$ the column repetition may affect the occupancy argument. Instead use [(4.6)](#eq-middle-completion). Since $0\notin Z$, the central case is already excluded. The two completed squares satisfy the diameter and common-label tests of Lemma [6.3](equal-counts.md#lem-paired4). One can check the transfer on the full table of $86$ triples using the invariant $`\sum_{z\in Z}(z^2+\vert z\vert )`$. Keeping the values

```math
\begin{aligned}
&4300,\ 5460,\ 6780,\ 8260,\\
&9900,\ 11700,\ 13660,\ 15780
\end{aligned}
```

leaves precisely the $16$ ordered regular triples with positive labels $4,8,12,16$ ([`Eq19Core`](../lean/Queen75/Eq19Core.lean)). The forcing argument for the other ten labels in each direction uses only the covered rectangles with their possible omissions. Thus for each $i$ the two lists of colour $i+1$ in the frame $`(p_i,q)`$ both contain

```math
K=\{-16,-14,\ldots,14,16\}.
```

### Distance between centres

Consider the product $`X_1\times Y_0`$ in the frame $`(p_0,q)`$. Both coordinates are odd. For a fixed column $x$, at most four rows can use an entry outside $K$. Every other row satisfies $\big\vert \vert y\vert -\vert x\vert \big\vert \le16$. If two column magnitudes differed by at least $24$, the two intervals for $\vert y\vert$ would overlap in at most five odd magnitudes. The $19$ rows would have at most $10+8=18$ positions. Thus the column magnitudes have spread at most $22$.

Write $`t=p_1-p_0`$ and $b=2n\ge4$. These columns are $Z+t$ with one omission. If $t\ge5$, among the pairs

```math
\begin{gathered}
(b+18,-b),\\
(b+16,-b),\\
(b+18,-b-2)
\end{gathered}
```

at least one survives the omission. After adding $t$, each pair has magnitude difference at least $24$. Negation treats $t\le-5$. Since $t$ is odd, $\vert t\vert \le3$.

### Truncated second moments

Assign to each column and row occurrence the respective costs

```math
\begin{aligned}
P(x)&=\min\{196,(x-p_0)^2,(x-p_1)^2\},\\
Q(y)&=\min\{196,(y-q)^2\}.
\end{aligned}
```

For a queen with translated labels $d,s$ in its own colour frame,

```math
\begin{aligned}
&2(P(x)+Q(y))\\
&\quad\le\min(784,d^2)+\min(784,s^2).
\end{aligned}
```

If either square reaches the cap it alone suffices. Otherwise the parallelogram identity applies. Each list costs at most $`\sum_{z\in K}z^2+2\cdot784=3200`$, giving a total coordinate cost at most $6400$.

On the other hand the deficit from $196$ on distinct columns sums to at most

```math
\begin{aligned}
&\max_{\lvert t\rvert \le3}\sum_{j=-16}^{16}\Bigl(196\\
&\quad{}-\min\{196,j^2,(j-t)^2\}\Bigr)=4240.
\end{aligned}
```

The interval displayed contains the entire support. For rows the same sum at $t=0$ is $3654$. Allowing the maximum further deficit of $196$ for the extra occurrence on each axis gives a total cost at least $74\cdot196-4240-3654=6610$. This contradiction completes the proof. ∎

---

[← The nine vacancy profiles](nine-profiles.md) · [Contents](README.md) · [The 20 by 19 rectangles →](twenty-by-nineteen.md)
