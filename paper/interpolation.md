# Diagonal covers and interpolation

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-tools"></a>

The colour of $(x,y)$ is $x+y\bmod 2$. Its two diagonal labels are $d=y-x$ and $s=y+x$. For colour $c$, let $`D_c,S_c`$ list these labels over all queens of that colour, with multiplicity. A point of $`X_i\times Y_j`$ cannot be covered horizontally or vertically. Its attacker must have colour $i+j\bmod 2$. Consequently

<a name="eq-vacancy"></a>**(2.1)** *Coverage of vacant intersections*

```math
\begin{aligned}
&(x,y)\in X_i\times Y_j\\
&\;\Longrightarrow\; y-x\in D_{i+j}\;\text{or}\; y+x\in S_{i+j}.
\end{aligned}
```

This condition on the four rectangles is also sufficient for domination, since any square off their union lies in an occupied row or column.

More generally, a pair of lists $D,S$ *covers* a product $X\times Y$ if the analogous disjunction holds at each of its points. The sets $X,Y$ have distinct elements, with no spacing condition unless specified. The lists $D,S$ may have different lengths. We use $\sqcup$ for multiset union, $`[a,b]_h`$ for the progression from $a$ to $b$ in steps of $h$, and $\pm E=E\cup(-E)$. Intervals of coordinates contain integers. Under translation of the origin to $(p,q)$ each difference label decreases by $q-p$ and each sum label by $p+q$. Transposition negates the difference labels, whereas reflecting the first coordinate exchanges the two lists. These rules concern diagonal covers. If such a cover extends to a reflected point, the reflected point need not itself be a vacant board line.

<a name="lem-perimeter"></a>

**Lemma 2.1 (Perimeter bound).** If $X,Y$ are nonempty and $D,S$ cover $X\times Y$, then

```math
\begin{aligned}
&|X|+|Y|\\
&\quad\le |\mathrm{supp}\,D|+|\mathrm{supp}\,S|+2\\
&\quad\le |D|+|S|+2 .
\end{aligned}
```

**Proof.** For both sizes at least two, the extreme rows and columns contain $2(\vert X\vert +\vert Y\vert -2)$ points of the product. A straight line of either diagonal direction intersects the boundary of the enclosing rectangle in at most two points. For a single row or column each label covers at most one point, giving the stronger bound with $1$ in place of $2$. ∎

## 2.1 A coefficient identity

The following form of the interpolation argument of [[3]](README.md#ref-3) will be useful even when the two directions supply different numbers of labels. Set

```math
\begin{aligned}
E_j(U)&=[t^j]\prod_{u\in U}(1-ut),\\
H_j(U)&=[t^j]\prod_{u\in U}(1-ut)^{-1},\\
C_{a,b}(k)&=[t^k](1-t)^a(1+t)^b.
\end{aligned}
```

The sign in $`E_j`$ is included. A coefficient with a negative index is zero. For a list $U$ put $`p_j(U)=\sum_{u\in U}u^j`$. Logarithmic differentiation gives, for $j\ge1$,

```math
\begin{aligned}
j E_j&=-\sum_{\ell=1}^j p_\ell E_{j-\ell},\\
j H_j&=\sum_{\ell=1}^j p_\ell H_{j-\ell}.
\end{aligned}
```

<a name="lem-interpolation"></a>

**Lemma 2.2.** Suppose $D,S$ of lengths $a,b$ cover the nonempty product $X\times Y$. Let $i,j\ge0$, $k=\vert X\vert -1-i$, $r=a+b+i+j+2-\vert X\vert -\vert Y\vert$. For $r\ge0$ sum over nonnegative integers $\alpha,\beta,u,v$ with $\alpha\le a$ and $\beta\le b$. Then

<a name="eq-interpolation"></a>**(2.2)** *The interpolation identity*

```math
\begin{aligned}
&\sum_{\alpha+\beta+u+v=r}\Bigl(E_\alpha(D)E_\beta(S)H_u(X)H_v(Y)\\
&\qquad{}\cdot C_{a-\alpha,b-\beta}(k+u)\Bigr)=0 .
\end{aligned}
```

**Proof.** Write $`V_X(z)=\prod_{x\in X}(z-x)`$ and $`\mathcal{L}_X(f)=\sum_{x\in X}f(x)/V_X'(x)`$. The partial fraction decomposition of $`1/V_X(z)`$ at infinity gives $`\mathcal{L}_X(z^\ell)=H_{\ell+1-\vert X\vert }(X)`$ for $\ell\ge0$. Apply $`\mathcal{L}_X\mathcal{L}_Y`$ to

```math
x^i y^j\prod_{d\in D}(y-x-d)\prod_{s\in S}(y+x-s).
```

Its values on the product are zero. Choosing $\alpha$ and $\beta$ constant factors leaves the homogeneous product $(y-x)^{a-\alpha}(y+x)^{b-\beta}$ with multiplier $`E_\alpha(D)E_\beta(S)`$. A surviving term has $x$-degree $\vert X\vert -1+u$ and $y$-degree $\vert Y\vert -1+v$ including the test monomial. Comparing degrees gives precisely [(2.2)](#eq-interpolation). ∎

For $r=0$ and $i=j=0$, equality in the perimeter bound for the list lengths therefore forces $`C_{a,b}(\vert X\vert -1)=0`$. For example, a $10\times9$ product needs at least $18$ labels, since $`C_{a,17-a}(9)\ne0`$ for $0\le a\le17$. This last test follows by expanding the two binomials. For uniformity all such small tests can use $`C_{a+1,b}(k)=C_{a,b}(k)-C_{a,b}(k-1)`$ and the analogous addition rule for $b+1$, starting with $`C_{0,0}(k)=\mathbf{1}_{k=0}`$.

The [adjacent-side argument](ten-nine.md) proves the same lower bound in all dimensions of the form $n+1$ by $n$.

The formal development uses an integer multiple of each functional. The nonzero factors cleared in doing so come from differences of distinct coordinates. The modules [`Expansion`](../lean/Queen75/Expansion.lean), [`Homogeneous`](../lean/Queen75/Homogeneous.lean) and [`TwoWeighted`](../lean/Queen75/TwoWeighted.lean) implement the convolution, with the four symmetric functions each scaled by $24$ for computations through degree four. Thus the one identity supplies exact tests on short lists of power sums even when the labels themselves are unknown.

---

[← The 75 × 75 board](introduction.md) · [Contents](README.md) · [Fully occupied parity classes →](occupied-parities.md)
