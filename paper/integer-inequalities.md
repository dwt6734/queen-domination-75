# Integer inequalities for the last two profiles

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-dual"></a>

We now exclude the configurations of Sections [6](equal-counts.md#sec-four) and [7](unequal-counts.md#sec-unequal). The argument uses a single inequality for the four rectangles. Linear programming can be used to find its coefficients. For the proof it suffices to supply integer values that satisfy the stated inequalities and to show that the certificates cover all configurations.

## 8.1 The four rectangles

Recall the sets and the two diagonal lists in translated coordinates,

```math
\begin{gathered}
Z_A=\pm[A-18,A]_2,\quad K=[-16,16]_2,\\
X=Z_A\setminus\{m\},\quad Y=Z_A\setminus\{n\},\\
D=K\sqcup E_D,\quad S=K\sqcup E_S .
\end{gathered}
```

Here $A$ is in $`[24,36]_2`$ or $`[23,37]_2`$, and each extra list has length two. Call the colour with even translated labels the first colour. Its two lists $D,S$ cover $X\times Y$ and $T\times R$. In this section $D',S'$ denote the lists of the other colour, covering $T\times Y$ and $X\times R$. All four lists have length 19. The complementary vacancy sets $T,R$ have parity opposite to $A$, sizes $18$ or $19$, and $\vert T\vert +\vert R\vert \le37$.

On each selected axis one of $A,A-2$ and one of $-A,-A+2$ survive. The whole translated board therefore has coordinate magnitudes at most $`M_A=76-A`$, and $T,R$ have magnitudes at most $75-A$ by parity. If the two deletions have magnitude $A-18$, the surviving outer endpoints improve the latter bound to $73-A$.

## 8.2 A necessary inequality

For a price function $f$ on nonnegative integers put $`f[U]=\sum_{u\in U} f(\vert u\vert )`$, with multiplicities. Fix a nonnegative coordinate price $F\le H$ and two label prices $U,V$ which may take either sign. At each possible queen position $(x,y)$ require the first inequality for the first colour and the second inequality for the other colour.

<a name="eq-charge"></a>**(8.1)** *Prices at a queen position*

```math
\begin{aligned}
&U(|y-x|)+U(|y+x|)\\
&\qquad\le F(|x|)+F(|y|),\\
&V(|y-x|)+V(|y+x|)\\
&\qquad\le F(|x|)+F(|y|).
\end{aligned}
```

It suffices to test ordered magnitudes $`0\le l\le r\le M_A`$, since the unordered label magnitudes are $r-l,r+l$. The second inequality only requires $l,r$ of opposite parity.

Choose finitely supported weights $`w_{tz}\ge0`$, with $t\ge0$ and $`z\in[A-18,A]_2`$. For a constant $C$ define

<a name="eq-price"></a>**(8.2)** *The three weighted sums*

```math
\begin{aligned}
W(t)&=\sum_z w_{tz},\\
J(z)&=\sum_t w_{tz},\\
V(b)&=\sum_{\substack{t,z\\ b\in\{|t-z|,t+z\}}}w_{tz}-C.
\end{aligned}
```

Finally take $`h_T,h_R\ge H`$ and set

```math
\begin{aligned}
\Delta_T(t)&=\max\{0,h_T-F(t)-W(t)\},\\
\Delta_R(t)&=\max\{0,h_R-F(t)-W(t)\}.
\end{aligned}
```

<a name="lem-dual"></a>

**Lemma 8.1.** With $I=[-55,55]\cap\mathbb{Z}$, a certificate satisfying [(8.1)](#eq-charge)–[(8.2)](#eq-price) rules out the configuration if

<a name="eq-target"></a>**(8.3)** *The strict inequality for exclusion*

```math
\begin{aligned}
&U[D]+U[S]+2F[Z_A]+18(h_T+h_R)\\
&\quad> 2F[I]+38C+\Delta_T[T]+\Delta_R[R]\\
&\qquad{}+F(\lvert m\rvert)+J(\lvert m\rvert)\\
&\qquad{}+F(\lvert n\rvert)+J(\lvert n\rvert).
\end{aligned}
```

**Proof.** Put $\rho=\vert T\vert +\vert R\vert -36$. On the first axis there are exactly $38-(75-19-\vert T\vert )=\vert T\vert -18$ occurrences of occupied coordinates beyond their first occurrences. Each costs at most $H$. The distinct occupied lines and the vacant lines give the full interval on that axis, which lies in $I$. Because $F$ is nonnegative we may extend the sum over that interval to $I$. Adding the analogous estimate for the second axis and summing [(8.1)](#eq-charge) over all queens gives

<a name="eq-expense"></a>**(8.4)** *Summing over all queens*

```math
\begin{aligned}
&U[D]+U[S]+V[D']+V[S']\\
&\quad{}+F[T]+F[R]+2F[Z_A]\\
&\quad\le 2F[I]+\rho H\\
&\qquad{}+F(|m|)+F(|n|).
\end{aligned}
```

Fix $t,z$ from [(8.2)](#eq-price). Let $`N_T(t)`$ count signed elements of $T$ of magnitude $t$, and let $b(t,z)$ count occurrences in $D',S'$ whose magnitude is in $`\{\vert t-z\vert ,t+z\}`$. At fixed magnitudes of opposite parity each signed label in a given direction covers at most one point. Indeed two distinct points on one diagonal would require both signs reversed and the two magnitudes equal. When $t=0$ the candidate label magnitudes coincide and are counted only once. Thus

```math
\begin{aligned}
2N_T(t)&\le b(t,z)+2\mathbf{1}_{z=|n|},\\
2N_R(t)&\le b(t,z)+2\mathbf{1}_{z=|m|}.
\end{aligned}
```

These estimates also hold trivially when $t$ has the wrong parity. The indicators allow for the deletion of one sign in $Y$ or $X$, which removes at most two points in either product. Average the two bounds before multiplying by $`w_{tz}`$ and summing. There are $38$ label occurrences of the other colour, so

```math
\begin{aligned}
&V[D']+V[S']\ge W[T]+W[R]\\
&\qquad {}-J(|m|)-J(|n|)-38C .
\end{aligned}
```

The threshold inequalities give

```math
\begin{aligned}
&F[T]+W[T]+F[R]+W[R]\\
&\quad\ge18(h_T+h_R)+\rho H\\
&\qquad{}-\Delta_T[T]-\Delta_R[R].
\end{aligned}
```

Substitution into [(8.4)](#eq-expense) cancels $\rho H$ and contradicts [(8.3)](#eq-target). ∎

The proof is implemented in [`FourthLPCharge`](../lean/Queen75/FourthLPCharge.lean), [`FourthLPDual`](../lean/Queen75/FourthLPDual.lean), [`FourthLPSound`](../lean/Queen75/FourthLPSound.lean) and their variants for the exceptional entries. The certificates store three integers $`P_F,P_U,P_V`$ encoding arrays by $d(P,i)=\lfloor P/2^{32i}\rfloor\bmod 2^{32}$. The checker reads

```math
\begin{aligned}
F(i)&=\min\{H,d(P_F,i)\},\\
U(i)&=d(P_U,i)-10^9,\\
\widehat V(i)&=d(P_V,i)-C.
\end{aligned}
```

It checks $V(i)\le\widehat V(i)$ for $`0\le i\le2M_A`$ and uses $\widehat V$ in the second inequality of [(8.1)](#eq-charge). This gives the required inequality for $V$. All computations use unbounded integers.

<a name="sec-common4"></a>

## 8.3 Common diagonal pairs

First consider [(common)](equal-counts.md#eq-common4), where the omissions $m,n$ can be unrelated. Fix one of the four displayed pairs $P$. In the cover of $T\times R$ we may arrange that both lists equal $`H_P=K\sqcup P`$. Indeed transposition negates the differences alone, and negating both coordinates negates both lists. These operations allow all four choices of signs. The inequalities use magnitudes and permit the roles of the two axes to be exchanged.

Put $`\mathcal O=\{t\in\mathbb{Z}:t\text{ odd},\ \vert t\vert \le75-A\}`$. Write $t\sim r$ if $`r-t\in H_P`$ or $`r+t\in H_P`$. This relation is invariant under $t\mapsto-t$, even when $P\ne-P$. Let $a,b$ be the least and greatest magnitudes in $T$. Both are positive odd integers with $a+16\le b\le75-A$, since $T$ contains at least nine distinct magnitudes. Define

```math
\begin{aligned}
R^*&=\{r\in\mathcal O:a\sim r,\ b\sim r\},\\
T^*&=\{t\in\mathcal O:a\le |t|\le b,\\
&\qquad |\{r\in R^*:t\sim r\}|\ge18\}.
\end{aligned}
```

The entire product is covered, so $`R\subseteq R^*`$ and then $`T\subseteq T^*`$. We discard $`\vert R^*\vert <18`$.

For each remaining pair of extrema the check finds a certificate with two lists $T',R'$ containing $`T^*,R^*`$ respectively. The certificate checks [(8.1)](#eq-charge) for the first colour whenever both label magnitudes lie in $`\{\vert z\vert :z\in H_P\}`$, and for the second colour on every opposite-parity pair of coordinates. Its integer $M$ satisfies $F(\vert z\vert )+J(\vert z\vert )\le M$ for all $`z\in Z_A`$. The strict inequality tested is

```math
\begin{aligned}
&2U[H_P]+2F[Z_A]+18(h_T+h_R)\\
&\quad >2F[I]+38C+2M\\
&\qquad{}+\Delta_T[T']+\Delta_R[R'] .
\end{aligned}
```

Since the deficits are nonnegative, this implies [(8.3)](#eq-target) for the actual lists and every pair of omissions.

| $P$ | Cases | Certs. | Min. |
| --- | ---: | ---: | ---: |
| $`\{18,-18\}`$ | 294 | 60 | 179100 |
| $`\{L,-L\}`$ | 205 | 55 | 137748 |
| $`\{18,L\}`$ | 231 | 63 | 1273697 |
| $`\{18,-L\}`$ | 227 | 62 | 1273693 |
| Total | 957 | 240 | 137748 |

For each pair, the columns give the number of extrema cases, the number of certificates and the least surplus. The counts range over the seven even values $24\le A\le36$. A single certificate can contain the required lists for several pairs of extrema. The tests in [`FourthLPCert`](../lean/Queen75/FourthLPCert.lean) and [`FourthLPSupport`](../lean/Queen75/FourthLPSupport.lean) are applied in [`FourthLPApply`](../lean/Queen75/FourthLPApply.lean). The integer margins can also be recomputed directly from the 28 data modules with [`tools/fourth_audit.py`](../lean/tools/fourth_audit.py).

## 8.4 Signed extreme points

For all remaining cases reflect the two axes independently so that $`m=n=N>0`$. Here $N=A$ or $A-18$. Transposing the board preserves each normalized alternative of Lemma [6.5](equal-counts.md#lem-chart4) and Proposition [7.4](unequal-counts.md#prop-unequal-band), since the prescribed difference pairs are either symmetric or free within a residue class stable under negation. Exchange the two thresholds along with the axes.

<a name="lem-tops"></a>

**Lemma 8.2.** Choose $x\in T,y\in R$ of largest absolute value on each axis and order the axes so that $p=\vert x\vert \ge q=\vert y\vert$. Then

```math
\begin{gathered}
17\le q\le p\le q+4,\\
|t|\ge p-24\ (t\in T),\\
|r|\ge q-24\ (r\in R).
\end{gathered}
```

If $p=q+4$, then $-y\in R$. This conclusion holds also in the unequal split with even $A$ if $p=q+2$ and $x\equiv y\pmod{4}$.

**Proof.** There are at most $17$ integers of either fixed parity in $[-16,16]$. For the fixed column $x$, at most four rows can be covered by the four extra entries. At least fourteen rows thus have magnitude in $[p-16,q]$. A gap $p-q\ge6$ gives at most six radii in this interval and at most twelve rows. The gap is even. When it is four, all fourteen signs of the seven possible radii must occur.

Fix $t\in T$ and discard rows using extra labels against either $x$ or $t$. At least ten remain. Their magnitudes lie between $p-16$ and $\vert t\vert +16$. A spread $p-\vert t\vert \ge26$ allows at most four radii of the required parity. This proves the assertion about $T$, and interchanging the roles proves the one about $R$.

In the last case of the lemma, at least eight elements $r\in R$ are congruent to $-y$ modulo four by the residue bound for the unequal split. Now $r-x\equiv2$ and $r+x\equiv0$ modulo four. The extra differences are divisible by four and the extra sums are $2$ modulo four. Hence each such $r$ has to use $K$. Its magnitude lies in $[q-14,q]$. Each of the eight odd radii in this interval admits just one sign in the prescribed residue class. All must be present, in particular $-y$. ∎

For fixed $A$, the finite index of a test is the triple $(N,x,y)$. Run over both choices of $N$ and both signs of all magnitudes of parity opposite to $A$ satisfying

```math
\begin{gathered}
17\le q\le p\le\min(q+4,75-A),\\
N=A-18\ \Longrightarrow\ p\le73-A .
\end{gathered}
```

A triple can be tested with $-y$ replacing $y$ precisely in the two situations allowed by Lemma [8.2](#lem-tops) in our check. No claim about availability of a sign in other situations is needed.

## 8.5 Charging the extra entries

For fixed $x,y$ define

```math
\begin{aligned}
I_T&=2\sum_{i\in[q-16,p]_2}\Delta_T(i),\\
I_R&=2\sum_{i\in[p-16,q]_2}\Delta_R(i).
\end{aligned}
```

The lower endpoints are positive. Let $`P_T(t)`$ equal $`\Delta_T(\vert t\vert )`$ when $`p-24\le\vert t\vert <q-16`$ and zero otherwise. Define $`P_R(r)`$ analogously with $p,q$ exchanged and $`\Delta_R`$ in place of $`\Delta_T`$. Put

```math
\begin{aligned}
d(z)&=U(|z|)-P_T(y-z)\\
&\quad{}-P_R(x+z),\\
s(z)&=U(|z|)-P_T(z-y)\\
&\quad{}-P_R(z-x).
\end{aligned}
```

Indeed a $t\in T$ missed by the inner sum must use an extra label at $(t,y)$, so $t=y-z$ for a difference or $t=z-y$ for a sum. At $(x,r)$ the corresponding possibilities are $r=x+z$ or $r=z-x$. Thus charging the two possible penalties to every extra entry accounts for all deficits outside the inner sums. Multiple charges only weaken the resulting lower bound.

Define the base value

```math
\begin{aligned}
b={}&2U[K]+2F[Z_A]+18(h_T+h_R)\\
&-2F[I]-38C-2\bigl(F(N)+J(N)\bigr)\\
&-I_T-I_R.
\end{aligned}
```

A sufficient condition for [(8.3)](#eq-target) is now

```math
b+\sum_{z\in E_D}d(z)+\sum_{z\in E_S}s(z)>0.
```

Let $`d_j,s_j`$ denote the respective minima over the signed integers $z\equiv j\bmod4$ with $`\vert z\vert \le2M_A`$. For $u=-18$ if $N=A$ and $u=18$ otherwise, put $L=2A-18$ and

```math
\begin{aligned}
a_j&=2d_j+s(u)+s(-L),\\
b_2&=d(18)+d(-18)+s(u)+s_2,\\
c_2&=d(L)+d(-L)+s(-L)+s_2 .
\end{aligned}
```

The three expressions minimize independently over the free slots in the three rows of Lemma [6.5](equal-counts.md#lem-chart4). The two restrictions in Proposition [7.4](unequal-counts.md#prop-unequal-band) leave only the first row with free differences divisible by four, or only the third row with a free sum congruent to two. In particular we may minimize twice at the same entry even if extra geometric constraints would forbid that coincidence.

<a name="tab-marks"></a>

**Table 2.** Tests on exceptional entries. In each case we require $b$ plus the indicated quantity to be positive.

| Case | Split and $A$ | Add to $b$ |
| ---: | --- | --- |
| 1 | Equal, even | $`\min(a_2,b_2,c_2)`$ |
| 2 | Unequal, even | $`a_0`$ |
| 3 | Unequal, odd | $`c_2`$ |

| Case | 1 | 2 | 3 |
| --- | ---: | ---: | ---: |
| Triples | 2268 | 2268 | 2496 |
| Tested | 1918 | 1540 | 2112 |
| Certs. | 90 | 71 | 32 |
| Min. | 208292 | 152263 | 76298 |

In Table [2](#tab-marks), triples are counted separately for each radius and split. The row labelled *Tested* counts distinct stored triples. For each triple in the specified range, the test finds either the triple itself or an allowed change of sign among the stored triples. Each stored triple is supplied with a certificate that satisfies the coordinate tests and the indicated strict inequality. A single certificate can serve many triples. The final two rows give the certificate count and the least surplus in integer units of the certificate.

For example, take $A=N=24$ and $(x,y)=(23,19)$ in Case 1. The trial [`c24_0`](certificate.md) in [`FourthABCData24`](../lean/Queen75/FourthABCData24.lean) uses

```math
\begin{aligned}
H&=5\,000\,000,\quad C=2\,500\,002,\\
h_T&=7\,332\,453,\quad h_R=7\,622\,829.
\end{aligned}
```

In the order of the terms defining $b$ we obtain

```math
\begin{aligned}
b={}&169999948+192152116\\
&+269195076\\
&-431932412-95000076\\
&-2(3038029+1259154)\\
&-20589920-9973020\\
={}&65257346 .
\end{aligned}
```

The adjusted minima $`d_2,s_2`$ are both $-6638206$. The three possible contributions are $-8244725,1927635,-5064268$, so even the smallest gives a surplus of $57012621$. The other trials are checked by the same integer operations in [`FourthABCComplete`](../lean/Queen75/FourthABCComplete.lean), [`UnequalABCComplete`](../lean/Queen75/UnequalABCComplete.lean) and [`OddComplete`](../lean/Queen75/OddComplete.lean), using their respective data modules. The selection theorems apply the sign and axis transformations before invoking the bound. The arithmetic and the coverage of the triples can also be tested by [`recheck.py`](../lean/tools/recheck.py).

A [worked certificate](certificate.md) traces this calculation from the stored integer data.

<a name="conclusion"></a>

### Proof of Theorem [1.1](introduction.md#thm-main)

A dominating set of $38$ squares must give one of the profiles in Table [1](introduction.md#tab-cases). Sections [4](excess-occurrences.md#sec-middle) and [5](twenty-by-nineteen.md#sec-third) exclude the first seven. For either remaining profile, Lemma [6.1](equal-counts.md#lem-split4) gives the split modulo four. For equal counts, Proposition [6.4](equal-counts.md#prop-band4) and Lemma [6.5](equal-counts.md#lem-chart4) give either the common pairs excluded in Section [8.3](#sec-common4) or the first row of Table [2](#tab-marks). For unequal counts, Proposition [7.4](unequal-counts.md#prop-unequal-band) gives the second or third row. In every row the strict inequality of Lemma [8.1](#lem-dual) holds, a contradiction. Taking supports and extending smaller sets as in Section [1](introduction.md#sec-intro) proves the lower bound for every indexed placement. The distinct squares in [(1.1)](introduction.md#eq-witness) give equality. Adding unused squares gives each size through $75^2$, the largest possible size of an injective placement. Allowing repetitions gives an indexed family for every $`k>39`$. ∎

---

[← The unequal split](unequal-counts.md) · [Contents](README.md) · [Formal verification and reproducibility →](formal-proof.md)
