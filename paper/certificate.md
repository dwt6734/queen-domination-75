# An integer certificate at radius 24

Suppose that 38 distinct queens dominate the $75\times75$ board. In the [exceptional equal-count case](equal-counts.md#lem-chart4) of [§8](integer-inequalities.md), take $A=m=n=24$ after reflection. In translated coordinates put

```math
\begin{aligned}
Z&=\{\pm6,\pm8,\ldots,\pm24\},\\
K&=\{-16,-14,\ldots,16\}.
\end{aligned}
```

The vacant columns are $X\cup T$ and the vacant rows are $Y\cup R$, where $`X=Y=Z\setminus\{24\}`$. Both $T$ and $R$ consist of odd integers and each has at least 18 elements. We shall exclude the [signed extrema](../lean/Queen75/FourthABCData24.lean#L25-L26)

```math
\begin{gathered}
23\in T,\quad 19\in R,\\
\max_{t\in T}|t|=23,\quad \max_{r\in R}|r|=19.
\end{gathered}
```

This is the triple $(N,x,y)=(24,23,19)$ in the first family of [exceptional cases](integer-inequalities.md#tab-marks). One certificate rules out every choice of the remaining vacant lines for this triple.

### An inequality for the four rectangles

The 19 queens of one colour cover $X\times Y$ and $T\times R$ by diagonals. Their lists of diagonal labels (row minus column, row plus column) are $`D=K\sqcup E_D`$ and $`S=K\sqcup E_S`$. By [Proposition 6.4](equal-counts.md#prop-band4) each extra list has two entries congruent to $2$ modulo $4$. The other 19 queens cover both cross products with lists $D',S'$. For any list $B$ write $`f[B]=\sum_{b\in B}f(\vert b\vert )`$, counting repetitions.

The [certificate `c24_0`](../lean/Queen75/FourthABCData24.lean#L9-L14) supplies coordinate prices $0\le F\le H$, label prices $U,V$ for the respective colours and 37 nonnegative weights $`w_{tz}`$ on pairs of positive odd and even magnitudes with $`z\in\{6,8,\ldots,24\}`$. Set

```math
\begin{aligned}
W(t)&=\sum_z w_{tz},\\
J(z)&=\sum_t w_{tz},\\
V(i)&=\sum_{\substack{t,z\\i\in\{|t-z|,t+z\}}} w_{tz}-C.
\end{aligned}
```

Here $H=5\,000\,000$ and $C=2\,500\,002$. Read the three hexadecimal integers in the certificate in blocks of 32 bits, starting at the right with index zero and extending to the left by zeros. If their respective blocks at index $i$ are $`a_i,b_i,c_i`$, then

```math
\begin{aligned}
F(i)&=\min(H,a_i),\\
U(i)&=b_i-10^9,\\
V(i)&=c_i-C.
\end{aligned}
```

The last equality holds for this certificate throughout $0\le i\le104$. In general an upper bound for $V$ suffices. For $0\le l\le r\le52$ the [local tests](../lean/Queen75/FourthABCCheck.lean#L6-L14) give

```math
P(r-l)+P(r+l)\le F(l)+F(r)
```

for $P=U$ on all pairs and for $P=V$ on opposite parities. The two arguments on the left are the label magnitudes of a queen with coordinate magnitudes $l,r$. The board bound $52$ follows since the vacant lines include $-24$ and $22$ on both axes and the board has span $74$.

Put $`I=\{-55,\ldots,55\}`$ and $\rho=\vert T\vert +\vert R\vert -36$. There are $\vert T\vert -18$ repeated column occurrences and $\vert R\vert -18$ repeated row occurrences. The distinct occupied and vacant lines together cost at most $F[I]$ on each axis. Each repetition costs at most $H$. Thus summing the local tests over all queens gives

```math
\begin{aligned}
&U[D]+U[S]+V[D']+V[S']\\
&\quad{}+F[T]+F[R]+2F[Z]\\
&\qquad\le 2F[I]+\rho H+2F(24).
\end{aligned}
```

For a fixed pair $(t,z)$ in the support of the weights, a diagonal meets [at most one](../lean/Queen75/FourthLPCharge.lean#L22-L32) of the four sign choices since $t\ne z$. Each element of $T$ of magnitude $t$ therefore requires two labels against $\pm z$ in $Y$, allowing a loss of at most two labels in total when $z=24$. The same count applies to $R$ against $X$. Average these counts before weighting them, since the two products share the same lists. There are 38 label occurrences, so

```math
\begin{aligned}
&V[D']+V[S']\\
&\quad\ge W[T]+W[R]-2J(24)-38C.
\end{aligned}
```

### Accounting for the small radii

Take $`(h_T,h_R)=(7\,332\,453,7\,622\,829)`$ and set $`\Delta_B(i)=\max(0,h_B-F(i)-W(i))`$ for $B=T,R$. Since both thresholds exceed $H$,

```math
\begin{aligned}
&F[T]+W[T]+F[R]+W[R]\\
&\quad\ge 18(h_T+h_R)+\rho H\\
&\qquad{}-\Delta_T[T]-\Delta_R[R].
\end{aligned}
```

The terms in $\rho H$ cancel. To bound the deficits, charge both signs at every odd radius from 3 to 23 for $T$ and from 7 to 19 for $R$. These contributions are

```math
\begin{aligned}
I_T&=2\sum_{j=1}^{11}\Delta_T(2j+1)=20\,589\,920,\\
I_R&=2\sum_{j=3}^{9}\Delta_R(2j+1)=9\,973\,020.
\end{aligned}
```

Including absent signs only weakens the bound. The remaining prices $`P_T,P_R`$ agree with their respective deficits on $`\{1\}`$ and $`\{1,3,5\}`$ and vanish elsewhere. Writing $`E=E_D\sqcup E_S`$, we obtain the necessary inequality

```math
0\ge b+U[E]-P_T[T]-P_R[R],
```

where

```math
\begin{aligned}
b={}&2U[K]+2F[Z]+18(h_T+h_R)\\
&-2F[I]-38C-2(F(24)+J(24))\\
&-I_T-I_R\\
={}&169999948+192152116\\
&+269195076\\
&-431932412-95000076\\
&-2(3038029+1259154)\\
&-20589920-9973020\\
={}&65257346.
\end{aligned}
```

### The four extra labels

A residual column of magnitude 1 must use an extra label against row $19$, since both label magnitudes exceed $16$. Likewise a residual row of magnitude at most 5 needs an extra label against column $23$. Charge both possible losses to each signed label $z$ by setting

```math
\begin{aligned}
d(z)&=U(\lvert z\rvert)-P_T(\lvert 19-z\rvert)\\
&\quad{}-P_R(\lvert 23+z\rvert),\\
s(z)&=U(\lvert z\rvert)-P_T(\lvert 19-z\rvert)\\
&\quad{}-P_R(\lvert 23-z\rvert).
\end{aligned}
```

Any multiple charge decreases the adjusted total. Over the 52 signed candidates $z\equiv2\pmod{4}$, $\vert z\vert \le104$, the minima are $d(-26)=s(26)=-6\,638\,206$. For instance $U(26)=-4\,015\,377$, and the difference $-26$ incurs only the row penalty $`P_R(3)=2\,622\,829`$.

The cells $(-24,6),(6,-24)$ force the sum $-18$ or both differences $\pm30$. The cells $(-24,-6),(-6,-24)$ force the sum $-30$ or both differences $\pm18$. Minimizing every free entry independently gives the following lower bounds on the adjusted total.

| $`E_D`$ | $`E_S`$ | Lower bound |
| --- | --- | ---: |
| Both free | $-18,-30$ | $-8\,244\,725$ |
| $18,-18$ | $-18$ and one free | $1\,927\,635$ |
| $30,-30$ | $-30$ and one free | $-5\,064\,268$ |

For the first row the bound is $2d(-26)+s(-18)+s(-30)$, where $s(-18)=4\,507\,041$ and $s(-30)=524\,646$. Taking the least of the three bounds gives

```math
\begin{aligned}
0&\ge b+\sum_{z\in E_D}d(z)+\sum_{z\in E_S}s(z)\\
&\ge 65\,257\,346-8\,244\,725\\
&=57\,012\,621>0.
\end{aligned}
```

The [Lean test](../lean/Queen75/FourthABCCert.lean#L14-L70) uses the integer threshold $1-b$ for the adjusted total. Its [soundness theorem](../lean/Queen75/FourthABCSound.lean#L117-L136) excludes this case. The [completeness theorem](../lean/Queen75/FourthABCComplete.lean) handles the full family of equal-count exceptional cases.

From the repository root, run [the integer check](../lean/tools/recheck.py#L44-L127) with `python3 lean/tools/recheck.py`. The line [`Worked example c24_0`](../logs/recheck.log#L3) records the three bounds and the surplus.

[Return to the paper](README.md)
