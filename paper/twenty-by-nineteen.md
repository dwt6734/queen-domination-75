# The 20 by 19 rectangles

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-third"></a>

<a name="prop-third"></a>

**Proposition 5.1.** Neither $((20,17),(19,18))$ nor $((20,18),(19,18))$ is the vacancy profile of a dominating set of 38 queens.

We first prove a restriction that also applies to the smaller profiles. All counts of diagonal labels in this section include multiplicities unless distinctness has been established.

<a name="lem-modthree"></a>

**Lemma 5.2.** Suppose a dominating set has 19 queens of each colour, at least 17 vacancies in each parity class on each axis, and at most 75 vacant lines in total. In any integral translate of the coordinates, at most 33 of the 38 labels of either colour are divisible by three.

**Proof.** One axis has exactly 37 vacancies, since each has at least 37. By transposition take the queen rows to be distinct. Suppose the first colour has at least 34 labels divisible by three. Each parity class of vacant lines contains a nonmultiple, since a residue modulo six occurs at most 13 times on the board. If one such class contained a multiple as well, take these two lines and the opposite vacancy class with which they form a rectangle of the first colour. Each opposite line must meet one of the two in a cell where neither label is divisible by three. Four exceptional labels cover at most eight such intersections. Thus none of the four classes contains a multiple.

At least 15 first-colour queens supply two multiples and hence lie in rows divisible by three. Only 25 rows are divisible by three, so for the second colour the counts $`d_i,s_i`$ of labels of residue $i$ satisfy $`d_0+s_0\le 19+10=29`$. On either rectangle of this colour write $`a_i,b_i`$ for the axis counts of residue $i$. Each of the two nonzero residues occurs at least $17-13=4$ times on each axis. The four rectangle bounds give

```math
a_i+b_j\le d_{j-i}+s_{j+i}+2\qquad (i,j\in\{1,2\}),
```

with subscripts modulo three. Summing the two with $i=j$ and the two with $i\ne j$ separately bounds the sum of the side lengths by $`\min(2d_0-s_0,2s_0-d_0)+23\le37`$. The two rectangles together account for at least 74 lines, so each has side sum 37. Thus $`2d_0-s_0,2s_0-d_0\ge14`$. If, for instance, $`d_0>s_0`$, then $`s_0\ge15`$ and $`d_0+s_0\ge31`$, impossible. Hence $`d_0=s_0=14`$. Both summed bounds are now sharp, so all four rectangle inequalities are equalities on each product. Subtracting the two equations with $j=1$ shows that $`a_1-a_2`$ is the same on both rectangles. Their column counts therefore have the same parity, yet sum to 37. ∎

## 5.1 Centring and the two parity alternatives

Choose $i,j$ with $`\vert X_i\vert =20`$ and $`\vert Y_j\vert =19`$. Translate columns by subtracting the mean of $`X_i`$ and rows by subtracting $37+j$. Denote the translated $`X_i,X_{1-i},Y_j,Y_{1-j}`$ by $X,T,Y,R$, respectively. Thus $Y$ is odd and $R$ even. By Lemma [3.2](colour-balance.md#lem-profile-reflect), $X=-X\subset[-37,37]$, the column centre is integral and is also the mean column of the 19 queens of colour $i+j$. Indeed the translated lists of this colour coincide, so the sum of the translated queen columns is zero. Their common list $H$ has 19 distinct entries, since a repetition would leave at most 36 distinct labels across both directions, whereas $20+19-2=37$ are required. Call the other lists $D,S$. The products $X\times Y,T\times R$ use $H$ in both directions, and $X\times R,T\times Y$ use $D,S$. Lemma [5.2](#lem-modthree) allows at most 16 members of $H$ in any one residue modulo three, by translating the rows.

Put $`p=g_{ij}`$. All queen rows are distinct. In the order $i,1-i$ for column parity and $j,1-j$ for row parity, the counts are

```math
\begin{aligned}
&\begin{pmatrix}p&p+j\\19-p-j&19-p\end{pmatrix},\\
&18-i\le 2p+j\\
&\qquad\le18-i+(|T|-17).
\end{aligned}
```

The bounds count occupied columns, allowing one repetition if $\vert T\vert =18$. Thus $p=8$ or $9$. Reducing the mean-column identity modulo two gives the parity of $X$ as $1-p\bmod 2$. For even $X$ we have $p=9$. For odd $X$ we have $p=8$ and $i=j=1$.

For later use, a $10$ by $9$, $10$ by $11$, or $11$ by $9$ rectangle requires at least $18,20,19$ labels, respectively. Also, on a $10$ by $10$ rectangle covered by 18 labels, the two direction counts must be odd. Indeed equality in the elementary bound for side lengths $a,b$ and direction counts $l,m$ requires

```math
\begin{aligned}
[t^{a-1}](1-t)^l(1+t)^m&=0,\\
l+m&=a+b-2.
\end{aligned}
```

For the first three pairs substitution of $l=0,\ldots,a+b-2$ gives no zeros, and for the square the coefficient is nonzero at every even $l$. These short tests are in [`ThirdOdd`](../lean/Queen75/ThirdOdd.lean).

In particular $X$ cannot have ten elements of residue 1 modulo three. Otherwise write $`y_k,h_k`$ for the residue counts of $Y,H$. The ten columns against the $`y_k`$ rows have only $`19-h_k`$ available labels. Hence $`y_k\le10`$, $`y_k+h_k\le11`$ when $`y_k>0`$, and $`h_k\le1`$ when $`y_k\ge9`$. Three positive $`y_k`$ would give $38\le33$, while two positive $`y_k`$ require the third $`h_k`$ to be at least 17.

## 5.2 Odd columns and two rectangles with the same labels

For this subsection $X$ is odd. Reduce all coordinates modulo four, writing $U[r]$ for the part of a list $U$ in residue $r$. The two parts of $X$ are negatives of one another and have size ten. Each part of $Y$ sees just 19 labels against either part of $X$, since the two residues used in $H$ are complementary. Thus the parts of $Y$ have sizes 10 and 9.

Put $u=\vert D[1]\vert$, $v=\vert S[1]\vert$. Among the queens supplying these lists, precisely the nine counted by $`g_{10}`$ have their two labels in opposite residues modulo four. Thus $u+v$ is odd. On $X\times R$ the two available totals are $19\pm(u-v)$. Against the larger part of $R$, both are at least 18, and they cannot both be at least 20. Hence $\vert u-v\vert =1$ and the row sizes are $10,8$ or $9,9$.

On $T\times Y$ the totals are $w=u+v$ and $38-w$. Each part of $T$ has size at most ten, since size 11 requires at least $20+19$ labels against the two parts of $Y$. Both parts are therefore nonempty. Each total is used on two products with combined side counts $\vert T\vert +19$, so each is at least $(\vert T\vert +19-4)/2$. Thus $`w\in\{17,19,21\}`$. If $\vert T\vert =18$, either a part of $T$ has size ten or both have size nine. In both cases each total is at least 18, forcing $w=19$.

Take the two products in $X\times R$ with total 18, writing them as $Z\times J$ and $(-Z)\times K$ with $\vert J\vert \ge\vert K\vert$. They use the *same* lists $L,M$, since changing both residues by two preserves their sum and difference modulo four. The possible direction counts are $(9,9)$ if $w=19$ and $(10,8)$ or $(8,10)$ otherwise. The latter require $\vert J\vert =\vert K\vert =9$ by the square test. Conversely, with nine labels each and two nine-row parts, Lemma [3.2](colour-balance.md#lem-profile-reflect) would translate $L$ onto $M$ by twice the column mean on each product. The translation is unique. The two means are negatives, so $P(Z)=0$, whereas ten entries in one odd residue give $P(Z)\equiv2\pmod{4}$. This leaves two cases.

### Nine labels in each direction

Now $\vert J\vert =10$ and $\vert K\vert =8$. The square conclusion of Lemma [3.2](colour-balance.md#lem-profile-reflect) gives centres $a,b$ with $W=Z-a=J-b$ symmetric and $L-(b-a)=M-(b+a)$. Reflection within one residue modulo four makes $a$ odd and $b$ even. Put $g=\vert a\vert$. Then $X=(W-g)\cup(W+g)$ and $\vert w\vert \le37-g$ for $w\in W$. In the translated second rectangle the columns are $W-2a$. Since the two translated label lists coincide, we may adjoin the negatives of these columns without adding labels. Thus

```math
|(W-2g)\cup(W+2g)|+8\le20.
```

This union has size ten plus the number of $w\in W$ with $w+4g\notin W$. Hence $W$ consists of at most two maximal progressions of step $4g$. One has length at least five and $16g\le2(37-g)$, giving $g=1$ or $3$.

If $g=3$, the ten elements of $W$ cannot all be multiples of three, since they would lie in one residue modulo 12 in $[-34,34]$. Symmetry then supplies progressions in both nonzero residues, leaving no multiple. The same holds for $X$, contrary to the restriction modulo three. For $g=1$, the five positive elements of $W$ are consecutive at step four. A gap between consecutive positive elements $w,w'$ with $`w'>w+4`$ would give three distinct ends $w,-w',\max W$. Hence

<a name="eq-third-band"></a>**(5.1)** *The symmetric band*

```math
\begin{aligned}
&X=B_A:=\{\pm(A-2i):0\le i\le9\},\\
&19\le A\le37,\quad A\ \text{odd}.
\end{aligned}
```

Here $A=1+\max W$, and $`\min(W\cap\mathbb{Z}_{>0})\ge2`$.

### Ten labels in one direction and eight in the other

Negating the columns on both products exchanges the directions, so take $\vert L\vert =10$, $\vert M\vert =8$. We give the elimination explicitly because the shared labels on the two products are essential.

Write $`x_r,y_r,t_r`$ for the complete homogeneous polynomials of degree $r$ in $Z,J,K$, respectively. Write $`d_r,s_r`$ for the coefficients of $z^r$ in $`\prod_{\ell\in L}(1-\ell z)`$ and $`\prod_{\ell\in M}(1-\ell z)`$. For $1\le r\le4$ and $10-r\le k\le9$, the two interpolation equations are $`P_{rk}=Q_{rk}=0`$, where

```math
\begin{aligned}
P_{rk}={}&\sum_{m+n+i+j=r}\Bigl(d_m s_n x_i y_j\\
&{}\cdot[z^{k+i}](1-z)^{10-m}(1+z)^{8-n}\Bigr)
\end{aligned}
```

and $`Q_{rk}`$ replaces $`x_i,y_j`$ by $`(-1)^i x_i,t_j`$. The test monomials are $x^{9-k}y^{r+k-10}$. At order one,

```math
\begin{aligned}
x_1-10y_1&=5(d_1+s_1),\\
-x_1-10t_1&=5(d_1+s_1).
\end{aligned}
```

Thus $`x_1=10g`$ with $`g=(y_1-t_1)/2`$ integral, since the rows are even. The residue of $`x_1`$ modulo four makes $g$ odd. Put $`B=4d_1-5s_1`$, $`h=x_2`$, $`k_4=x_4`$. We claim

<a name="eq-third-cubic"></a>**(5.2)** *The centred third moment*

```math
\sum_{z\in Z}(z-g)^3=0,
```

<a name="eq-third-four"></a>**(5.3)** *The fourth-order constraint*

```math
\begin{aligned}
&(3300g^2-15h)B^2\\
&\quad=-9424800g^4+85420g^2h\\
&\qquad{}-177h^2-25k_4.
\end{aligned}
```

To verify the arithmetic, add $`(d_1+s_1)/18`$ to all rows and labels, using the pre-translation values. The interpolation identities over $\mathbb Q$ are unchanged in form. Now $`d_1=-s_1=b=B/9`$, $`y_1=g`$, $`t_1=-g`$. Read the table from top to bottom. Solve each equation for the indicated variable and substitute in every remaining equation. The last column gives the coefficient at the time of elimination.

| Equation | Variable | Coefficient |
| :--- | :--- | ---: |
| $`P_{29}`$ | $`y_2`$ | $-140$ |
| $`Q_{29}`$ | $`t_2`$ | $-140$ |
| $`P_{28}`$ | $`d_2`$ | $70$ |
| $`P_{37}`$ | $`y_3`$ | $112$ |
| $`Q_{37}`$ | $`t_3`$ | $112$ |
| $`P_{38}`$ | $`d_3`$ | $315/8$ |
| $`Q_{38}`$ | $`x_3`$ | $-441/2$ |
| $`P_{39}`$ | $`s_2`$ | $4g/7$ |

The last two substitutions give $`10s_2=7(-455b^2-15960g^2+72h)`$ and $`x_3=12gh-440g^3`$, the latter equivalent to [(5.2)](#eq-third-cubic) by Newton's identities. Now $`P_{47}-Q_{47}+4(P_{46}-Q_{46})`$ reduces to

```math
\begin{aligned}
&8g\big(10s_3-7175b^3\\
&\quad{}-246330bg^2+1134bh\big).
\end{aligned}
```

Solve for $`s_3`$ and put $`U_j=P_{4j}+Q_{4j}`$. Expanding $`-48U_6+25U_7+64U_8+36U_9`$ gives $-672/5$ times the difference between the two sides of [(5.3)](#eq-third-four), with $B=9b$. Both cancellations of $g$ are legitimate. The integer calculation in [`ThirdMElim`](../lean/Queen75/ThirdMElim.lean) keeps the original row origin.

The scalar tests are invariant under $Z\mapsto-Z$ with $g\mapsto-g$ and $B$ held fixed. Thus we can test the residue $1\bmod4$. Take the ten-element subsets of $`\{-35,-31,\ldots,37\}`$ in increasing order. Retain integral means $g$ and impose [(5.2)](#eq-third-cubic). Write $`N_4`$ for the right side of [(5.3)](#eq-third-four) and $`D_4=3300g^2-15h`$. Require $`D_4\mid N_4`$, then require $`N_4/D_4`$ to be nonnegative and different from $2\bmod3$. For $`D_4=0`$ retain precisely $`N_4=0`$ and omit the quotient test. The successive counts are

```math
92378,\quad18478,\quad776,\quad22,\quad14.
```

The finite check in [`ThirdMCheck`](../lean/Queen75/ThirdMCheck.lean)–[`ThirdMTable`](../lean/Queen75/ThirdMTable.lean) branches on including or excluding each element, pruning only when too few remain. Of the fourteen sets, four contain no multiple of three, impossible for $X=Z\cup(-Z)$. In the remaining ten, $`X=B_A`$ for $A=19,21,\ldots,37$, one set per radius. This proves [(5.1)](#eq-third-band) throughout the odd case.

## 5.3 Recovering the nineteen rows

We show in both parity cases that for some integer $q$ and $h\in X$,

<a name="eq-third-lift"></a>**(5.4)** *Translation of the nineteen rows*

```math
Y-q=X\setminus\{h\}.
```

For even $X$, the two classes modulo four are symmetric of positive even size, since $0\notin X$ and one residue contains at most 19 possible coordinates. Against any one nonempty row class the two column classes use complementary parts of $H$, the same part in both directions on each product. If that row class had size at least 11, the two bounds would demand at least 40 labels in total by rounding each requirement for 11 rows up to an even number. Hence $Y$ splits as $10+9$. Choose a part of $H$ of size at most nine. It serves the ten-row class and the nine-row class against opposite parts of $X$. Their sizes are at most ten and eleven, respectively, hence both ten by evenness. The chosen part of $H$ has exactly nine labels.

On the ten-row product the square lemma translates the rows onto the columns by subtraction of an integer $q$ and makes the nine labels symmetric after the same shift. Adjoin the negatives of the nine translated rows of the other product. They remain covered. Zero cannot occur among these rows, as it would require ten different labels from a symmetric set of nine. The resulting symmetric row set has even size at least nine and at most ten by the rectangle bound. The centred square lemma identifies it with the other ten columns. This proves [(5.4)](#eq-third-lift).

For odd $`X=B_A`$, let $\alpha=\min Y$ and $\beta=\max Y$. Every row $y$ needs at least ten members of $H\cap(y+X)$. If $\beta-\alpha\ge2A$, the two extreme rows must share a label, which forces equality and the unique shared label $\alpha+A$. Their two label sets exhaust $H$. For an interior row $y$, a covering label $y-A$ must come from $\alpha+X$, or a covering label $y+A$ from $\beta+X$. Thus $Y-(\alpha+A)\subset X$.

Otherwise choose for each $y$ a covering label $y-A$ or $y+A$. These two ranges are disjoint and the 19 chosen labels exhaust $H$. The 18 columns other than $\pm A$ at row $\alpha$ can only use the lower range, and at row $\beta$ only the upper. Each range therefore has at least nine labels, giving $P(H)-P(Y)=\pm A$. The order-two interpolation equation on $X\times Y$ with test monomial $x$ and $P(X)=0$ gives

```math
\begin{aligned}
19N(X)={}&19N(Y)-P(Y)^2\\
&{}+20(P(H)-P(Y))^2.
\end{aligned}
```

Translate $Y$ to the even set $V=Y-\alpha+1-A\subset[1-A,A-1]$. Put $r=A-19$ and $`E=\{\pm(r+2i):1\le i\le9\}`$. By the identity and direct summation,

```math
\begin{aligned}
19N(V)&\ge 19N(B_A)-20A^2\\
&=19N(E)+18r^2.
\end{aligned}
```

The largest possible $N(V)$ is $N(E)+r^2$. Omitting one element of $E$ loses at least $(r+2)^2-r^2$, and using an extra point strictly inside $[-r,r]$ loses at least $r^2-(r-2)^2$ when $`r>0`$. Both exceed the allowance $r^2/19$ for even $0\le r\le18$ where applicable. Thus $`V=E\cup\{\epsilon r\}`$ for some $\epsilon=\pm1$ and $`V+\epsilon\subset B_A`$. This establishes [(5.4)](#eq-third-lift) also in the narrow case.

## 5.4 Completing the square and bounding the outer radius

Subtract $q$ from all row coordinates and labels, retaining the letters $Y,R,H,D,S$ in this new frame. Now $`Y=X\setminus\{h\}`$ and $H$ is even. In fact $0\in H$, since otherwise the cells $(y,y)$ force $H=2Y$. For even $X$ this precludes coverage between opposite classes modulo four. For odd $X$ all labels would be $2\bmod4$, whereas for any $t\in T$ there is an $r\in R$ congruent to $t\bmod4$, by the row split proved above.

Put $C=H\cap(-H)$. For $`x,y\in X\setminus\{h,-h\}`$, the cells $(x,\pm y),(y,\pm x)$ imply that at least one of $y-x,y+x$ belongs to $C$. Indeed the four tests require each of the four sign choices on the pair to have a member in $H$. Thus $C$ covers the inner square of side 18, so $\vert C\vert \ge17$. If $C$ covers the whole square then $C=H$ by the same bound. Otherwise, using symmetry under signs and interchange for coverage by $C$, choose an uncovered $(h,x)$ with $x\ne\pm h$. Write $\lambda=x-h$ and $\mu=-x-h$. The three cells $(h,x),(h,-x),(x,-h)$ require a member of $H$ in each of

```math
\{\lambda,-\mu\},\qquad\{\mu,-\lambda\},\qquad\{\mu,\lambda\}.
```

Neither $\lambda$ nor $\mu$ is in $C$, so both lie in $H\setminus C$. They are distinct and exhaust that difference. Any other uncovered $(h,x')$ forces the same pair, hence $x'=\pm x$. Therefore both $`C\cup\{\pm\lambda\}`$ and $`C\cup\{\pm\mu\}`$ cover the full square. Their intersection is $C$ since $h,x\ne0$.

Let

```math
\begin{aligned}
C_0&=\{0,\pm2,\ldots,\pm16\},\\
L_A&=2A-18,\\
I_A&=C_0\cup\{\pm18,\pm L_A\}.
\end{aligned}
```

The following are the precise table tests on the symmetric square covers $(X,H')$ in Lemma [3.3](colour-balance.md#lem-profile-radii).

1. For even $X$, either $H'$ has at least 17 multiples of three or $`X=B_A`$ for even $20\le A\le36$ with $`C_0\subseteq H'\subseteq I_A`$. No entry with such a $`B_A`$ has more than 16 multiples of three.
2. For odd $`X=B_A`$, $21\le A\le37$, the same inclusions hold. For $A=19$, all $d,s\in H'$ with $s-d\equiv2\pmod{4}$ satisfy $\vert s-d\vert \le34$.

These tests are evaluated in [`ThirdShape`](../lean/Queen75/ThirdShape.lean) and [`ThirdRegLabelsTable`](../lean/Queen75/ThirdRegLabelsTable.lean). In the even case the number of multiples of three in $H$ is the average of the two completion counts, or the single count when $H$ is symmetric. It is at most 16. Thus the first test determines $`X=B_A`$ and then applies to *both* completions. The inclusions pass to $H$ by intersection for the lower inclusion and union for the upper.

For $A=19$, choose one completion. It omits at most one label of $H$. Each of the eight queens counted by $`g_{ij}`$ has odd column $x$ in this frame. If both labels are in the completion then $\vert 2x\vert =\vert s-d\vert \le34$, placing it in a vacant column of $`B_{19}`$. At most two queens can use the omitted label since both direction maps are injective. This excludes $A=19$.

For even $A$ we also have $A\ge28$. Indeed the nine queens counted by $`g_{ij}`$ have both coordinates even. One label of magnitude $`L_A`$ paired with one of magnitude at most 18 would give $A-18\le\vert x\vert \le A$, again a vacant column. Two large labels give $`(\pm L_A,0)`$ or $`(0,\pm L_A)`$, and these two types cannot coexist since they share a signed label in one direction. The remaining queens of this group have $\vert x\vert ,\vert y\vert \le18$. If $A\le26$ their columns must lie in $`\{0,\pm2,\pm4,\pm6\}`$ and their rows in this set augmented by $h$. Unless the first type occurs, seven columns must serve nine queens despite at most one repetition. If the first type occurs, eight rows must serve nine queens with distinct rows. This proves the bound.

## 5.5 Integer inequalities for the remaining radii

We now have $`X=B_A`$, $`Y=B_A\setminus\{h\}`$ and $`C_0\subseteq H\subseteq I_A`$. We give the certificate test in full. It allows all pairings of the two large and small labels consistent with the bounds. The column and row origins are at most $37-A$ and $39-A$ from the board centre, respectively, by using the extreme two points on each side of $`B_A`$. Consequently all coordinates have magnitude at most $n=48$ for even $A$ and $n=55$ for odd $A$. The sets $T,R$ have parity opposite to $A$.

A certificate specifies supersets $T',R'$ of the possible $T,R$, integers $`F,e,c,h_T,h_R`$ with $`h_T\le F`$, even functions $f,u$ on signed integers, and finitely many nonnegative weights $`w_{az}`$ at $a\ge0$, $`z\in B_A`$ positive. Here an even function has equal values at opposite arguments. Require $0\le f\le F$ everywhere and $f(z)\le e$ on $`B_A`$. Set

```math
\begin{aligned}
W(a)&=\sum_z w_{az},\\
v(l)&=-c+\sum_{\substack{a,z\\|l|\in\{a+z,|a-z|\}}} w_{az}.
\end{aligned}
```

For $0\le x\le y\le n$, except when both are in $`B_A`$, verify

```math
\begin{aligned}
&u(y-x)+u(y+x)\le f(x)+f(y)\\
&\qquad (y-x,y+x\in I_A),\\
&v(y-x)+v(y+x)\le f(x)+f(y)\\
&\qquad (x+y\text{ odd}).
\end{aligned}
```

Changing signs or interchanging coordinates preserves these tests. The exception cannot contain a queen since its column is vacant. Write $`f[U]=\sum_{t\in U}f(t)`$ and $I=[-55,55]\cap\mathbb{Z}$. Summation over the queens, charging the possible repeated column at most $F$, gives

```math
\begin{aligned}
&2u[H]+v[D]+v[S]\\
&\quad{}+f[T]+f[R]+2f[B_A]\\
&\qquad\le 2f[I]+(|T|-17)F+e .
\end{aligned}
```

The last term pays for the missing row $h$.

For each $a,z$, the rows of $R$ of magnitude $a$ against the columns $\pm z$ give two cells per row. A given signed label in one direction reaches at most one such cell, since $a,z$ have opposite parity whenever such a row exists. Multiplying these counts by $`w_{az}`$ and summing gives $`v[D]+v[S]+38c\ge2\sum_{r\in R}W(\vert r\vert )`$. Set

```math
\begin{aligned}
b&=u[C_0]+2\min(u(18),u(L_A)),\\
\delta_T(t)&=(h_T-f(t))_+,\\
\delta_R(r)&=(h_R-f(r)-2W(|r|))_+,
\end{aligned}
```

where $`a_+=\max(a,0)`$. Since $u[H]\ge b$, $\vert R\vert =18$ and $`\vert T\vert \in\{17,18\}`$, a contradiction follows if

<a name="eq-third-margin"></a>**(5.5)** *The exclusion inequality*

```math
\begin{aligned}
&2b+2f[B_A]+18(h_T+h_R)\\
&\quad{}-\delta_T[T']-\delta_R[R']\\
&\qquad>2f[I]+38c+F+e .
\end{aligned}
```

Indeed $`\vert T\vert h_T-(\vert T\vert -17)F\ge18h_T-F`$.

For coverage, take $m,M$ to be the extreme magnitudes in $T$. Loop over all $0\le m\le M\le74-A$ of the required parity with $M-m\ge16$, necessary for 17 distinct coordinates. Allow both signs throughout this interval at step two. For $R$ allow the required parity up to magnitude $76-A$, retaining $r$ only if $`\{r-a,r+a\}`$ meets $`I_A`$ for each $a=m,M$. This follows from coverage of $T\times R$. A row pool smaller than 18 is impossible. Otherwise a certificate must contain both pools. If this test fails, repeat it for each deletion of one label in $`\{18,L_A,-L_A\}`$ from $`I_A`$ when forming the row pool. At least one of the three is absent from $H$.

The following counts give the number of certificates, the number of pairs $(m,M)$, the number requiring the deletion test, and the smallest strict margin in [(5.5)](#eq-third-margin). Even radii use the [`ThirdEvenData`](../lean/Queen75/ThirdEvenData28.lean) tables and odd radii the [`ThirdOpenData`](../lean/Queen75/ThirdOpenData21.lean) tables.

| $A$ | Certs. | Pairs | Split | Min. |
| ---: | ---: | ---: | ---: | ---: |
| 28 | 12 | 120 | 0 | 63258 |
| 30 | 9 | 105 | 0 | 3386 |
| 32 | 15 | 91 | 0 | 1633551 |
| 34 | 22 | 78 | 1 | 190615 |
| 36 | 14 | 66 | 2 | 190613 |
| 21 | 1 | 190 | 0 | 260315 |
| 23 | 8 | 171 | 0 | 193681 |
| 25 | 9 | 153 | 0 | 2022341 |
| 27 | 10 | 136 | 0 | 968035 |
| 29 | 9 | 120 | 0 | 2166750 |
| 31 | 9 | 105 | 0 | 144648 |
| 33 | 18 | 91 | 1 | 2097146 |
| 35 | 14 | 78 | 2 | 190605 |
| 37 | 8 | 66 | 1 | 2455917 |

Every pair passes, completing the proof of Proposition [5.1](#prop-third). This presentation uses the column-only hypothesis of [`Start.reject_chain`](../lean/Queen75/ThirdOpenEnd.lean) for both odd cases. The formal proof of [`Third.exclusions`](../lean/Queen75/ThirdMEnd.lean) uses the more specific row classification in [`ThirdRows`](../lean/Queen75/ThirdRows.lean) and a separate certificate per radius for the nine-label case. The general test above also covers that case without prescribing $R$. The program [`tools/third_audit.py`](../lean/tools/third_audit.py) repeats the finite tests and, with `--algebra`, the elimination.

---

[← The common square and two excess occurrences](excess-occurrences.md) · [Contents](README.md) · [The last profiles and the equal diagonal counts →](equal-counts.md)
