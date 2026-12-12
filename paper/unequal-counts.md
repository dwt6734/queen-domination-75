# The unequal split

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

<a name="sec-unequal"></a>

The remaining alternative of Lemma [6.1](equal-counts.md#lem-split4) has diagonal multiplicities $9,11$ in one order or the other. Its $10\times9$ and $9\times10$ rectangles share both lists of labels in the original orientation. This coupling is particularly useful at order four, where the interpolation equations impose a factorization on the two label sums. We first exploit it to recover the four sets of vacant coordinates. We then recover enough diagonal labels to locate the two omissions in the bands of Proposition [6.4](equal-counts.md#prop-band4).

## 7.1 The two rectangular covers

In this section use $r,x$ for the two parts of the selected vacant columns and $u,y$ for those of the selected vacant rows. Their sizes are respectively $10,9$ and $10,9$. Let $a,b$ be the residues of $r,u$ modulo four, so that $x,y$ have residues $a+2,b+2$. If necessary, negate the first coordinate, replacing $a$ by $-a$ and interchanging the two diagonal directions. The table pairs rectangles with the same two lists. In each pair we give the differences first and the sums second. Residues are taken modulo four.

| | $r\times u$, $x\times y$ | $r\times y$, $x\times u$ |
| :--- | :---: | :---: |
| Lists | $d,s$ | $f,g$ |
| Lengths | $9,11$ | $10,8$ |
| Residues | $b-a,b+a$ | $b+2-a,b+2+a$ |

For a list $v$, write $`v_j=\sum_{z\in v}z^j`$, counting all occurrences. In particular the order-one interpolation equation on $r\times y$ is

```math
14r_1-140y_1+70f_1+70g_1=0 .
```

Transposing $x\times u$ gives the same equation on $u\times x$ with labels $-f,g$. Hence the two means are

```math
\begin{aligned}
p&=r_1/10=y_1-(f_1+g_1)/2,\\
q&=u_1/10=x_1-(-f_1+g_1)/2 .
\end{aligned}
```

Both are integers. Indeed $`f_1\equiv 2(b+2-a)`$ and $`g_1\equiv0`$ modulo four. Consequently $p\equiv a$, $q\equiv b$ modulo two and $`p-q=y_1-x_1-f_1\equiv a-b\pmod{4}`$.

Replace the coordinates $(v,w)$ by $((v-p)/2,(w-q)/2)$ and transform differences and sums accordingly, subtracting $q-p$ and $q+p$, respectively, before division by two. Retain the letters for the transformed lists. Now $`r_1=u_1=0`$, both $r,u$ have a common parity $\rho$, and $x,y$ have parity $1-\rho$. The lists $d,s$ are even and $f,g$ are odd. Both $r\cup x$ and $u\cup y$ have diameter at most $37$, so $r,u$ separately have diameter at most $36$. The mean of each large part lies in its convex hull. Thus the smaller parts lie in $[-37,37]$ and

<a name="eq-unequal-h"></a>**(7.1)** *Bounds on the first moments*

```math
|x_1|,\ |y_1|\le 333 .
```

## 7.2 Elimination through order four

<a name="lem-unequal-mom"></a>

**Lemma 7.1.** Put $`Q=r_2`$, $`W=g_2`$, $`t=y_1`$ and $z=4t^2$. Then

```math
u_2=Q,\qquad r_3=u_3=0,\qquad r_4=u_4=:J .
```

At least one of the following two rows applies. The final column is the required value of $`245y_3`$.

| $\nu$ | $`(f_1,g_1,x_1)`$ | $`245y_3`$ |
| :---: | :---: | ---: |
| 0 | $(2t,0,-t)$ | $245t^3$ |
| 1 | $(0,2t,t)$ | $785t^3-30tW-42tQ$ |

In row $\nu$, set $\eta=2\nu-1$. Then $`x_j=\eta^j y_j`$ for $1\le j\le4$ and

<a name="eq-unequal-mom"></a>**(7.2)** *The second and fourth moments*

```math
\begin{aligned}
367500 J &{}= a_1z^2-a_2zW-a_3zQ\\
&\quad{}-275W^2+42280WQ\\
&\quad{}+43806Q^2,\\
140 y_2 &{}= a_4z-20W+112Q,\\
1470000 y_4 &{}= a_5z^2-a_6zW-a_7zQ\\
&\quad{}-38100W^2+79520WQ\\
&\quad{}+122304Q^2 .
\end{aligned}
```

Here the coefficients depend only on $\nu$.

| Coefficient | $\nu=0$ | $\nu=1$ |
| :---: | ---: | ---: |
| $`a_1`$ | 44100 | 176275 |
| $`a_2`$ | 35700 | 56650 |
| $`a_3`$ | 35280 | 107660 |
| $`a_4`$ | 35 | 55 |
| $`a_5`$ | 121275 | 583975 |
| $`a_6`$ | 23800 | 53600 |
| $`a_7`$ | 23520 | 251440 |

**Proof.** We specify the small linear eliminations, including the two unused rows at order four. Denote by $`H_j(v)`$ and $`E_j(v)`$ the coefficients of $T^j$ in $`\prod_{w\in v}(1-wT)^{-1}`$ and $`\prod_{w\in v}(1-wT)`$, respectively. For direct calculation start with $`H_0=E_0=1`$ and use

```math
\begin{aligned}
jH_j(v)&=\sum_{i=1}^j v_iH_{j-i}(v),\\
jE_j(v)&=-\sum_{i=1}^j v_iE_{j-i}(v).
\end{aligned}
```

In particular $`E_1(v)=-v_1`$. For $1\le l\le4$, take first $(v,w,\epsilon)=(r,y,1)$ and then $(u,x,-1)$. For each triple use $k=10-l,\ldots,9$ in increasing order. The resulting $2l$ rows are

<a name="eq-unequal-row"></a>**(7.3)** *Interpolation on the two rectangles*

```math
\begin{aligned}
&\sum_{i{+}j{+}c{+}e{=}l}\Bigl(\epsilon^i E_i(f)E_j(g)H_c(v)H_e(w)\\
&{}\cdot[T^{k+c}](1-T)^{10-i}(1+T)^{8-j}\Bigr)=0 .
\end{aligned}
```

Indeed multiply the vanishing polynomial on the rectangle by $V^{9-k}U^{l+k-10}$, with $V$ the first coordinate and $U$ the second. In the interpolation sum a monomial of bidegree $(9+c,8+e)$ contributes $`H_c(v)H_e(w)`$, which gives [(7.3)](#eq-unequal-row). This also yields the uncentred order-one equation above.

After substitution from preceding orders each row is linear in the power sums of the current order. The following table gives the columns to solve for, the number of rows used starting with the first, and the determinants in the stated order.

| $l$ | Columns | Rows | $\det M$ |
| ---: | :--- | :--- | ---: |
| 1 | $`x_1,y_1`$ | 2 | $-19600$ |
| 2 | $`u_2,x_2`$, $`y_2,f_2`$ | 4 | $2160900$ |
| 3 | $`r_3,u_3`$, $`x_3,y_3`$, $`f_3,g_3`$ | 6 | $-94119200/9$ |
| 4 | $`r_4,u_4`$, $`x_4,y_4`$, $`f_4,g_4`$ | 6 | $3241350$ |

For clarity, a direct way to evaluate the table is to form the left sides $P$ of the indicated rows, put $b=P(0)$ with the listed columns zero, and form column $i$ of $M$ as $`P(e_i)-b`$. Substitute $-M^{-1}b$ into all subsequent rows. With $`F=f_1`$ and $`G=g_1`$ the first two orders give

```math
\begin{aligned}
2y_1&=F+G,\; 2x_1=G-F,\; u_2=Q,\\
140 y_2&=35F^2-70FG+55G^2\\
&\;{}-20W+112Q,\\
350 f_2&=35F^2-55G^2\\
&\quad{}+440W+126Q .
\end{aligned}
```

Replacing $F$ by $-F$ gives $`x_2`$ from $`y_2`$. Order three gives $`r_3=u_3=0`$. After the last substitution the two remaining left sides are $3\Delta/70$ and $-3\Delta/5$, where

```math
\Delta=FG(-35F^2-45G^2+10W+14Q).
```

Write $F=2I$, $G=2N$. The factor in parentheses divided by four is

```math
-35I^2-45N^2+5W/2+7Q/2 .
```

Since $g$ consists of eight odd integers, $W\equiv0\pmod{4}$. Also $Q\equiv 10\rho\pmod{4}$. Thus this integer is congruent to $`I+N+\rho=y_1+\rho\equiv1\pmod{2}`$, using the nine entries of $y$. It follows that $FG=0$. Substituting $(2t,0)$ and $(0,2t)$ in the solved columns gives the displayed two rows and [(7.2)](#eq-unequal-mom). All divisions in the linear solves are by nonzero constants, so both rows remain available at $t=0$. ∎

## 7.3 Recovering the four axes

The next two checks use only sets of integers and exact comparisons. We give the enumeration rules to make the reductions reproducible independently of the stored witnesses.

<a name="lem-unequal-axes"></a>

**Lemma 7.2.** The procedure below gives a list of 57 ordered quadruples $(r,u,x,y)$ containing every possibility, up to order within each set. In every quadruple $r=u$ and $x=\eta y$ for the applicable row of Lemma [7.1](#lem-unequal-mom).

**Proof.** *The large parts.* For each nine-element subset $B$ of $`\{2,4,\ldots,36\}`$, adjoin zero and subtract the mean from all ten entries. Keep the set if the mean is integral and the third power sum vanishes. Every possible $r$ or $u$ occurs, since subtraction of its minimum gives precisely such a choice of offsets. This gives 286 sets from $\binom{18}{9}=48620$ choices. Form all ordered pairs within each class of common second power sum, including the diagonal pairs. There are 752 pairs.

For each pair draw the bipartite graph with one edge $(w-v,w+v)$ per $(v,w)\in r\times u$. A matching of size 21 requires 21 entries in $d,s$ together, since a label covers at most one of these edges. This rejects 725 pairs. To repeat the test, start with the empty matching and augment along paths from unmatched left vertices to unmatched right vertices, alternating unused edges with matched edges. Stop at size 21 or when no such path exists. The positive tests in the formal proof simply exhibit the 21 cells. Of the 27 remaining pairs, two have different fourth power sums, and the other 25 satisfy $r=u$.

*Recovering the moments of a small part.* For each of these 25 pairs, take both rows $\nu$ and each $h=0,\ldots,333$ as a possible $\vert t\vert$ by [(7.1)](#eq-unequal-h). With $z=4h^2$, put

```math
\begin{aligned}
b'&=42280Q-a_2z,\\
c'&=a_1z^2-a_3zQ\\
&\quad{}+43806Q^2-367500J .
\end{aligned}
```

The first equation of [(7.2)](#eq-unequal-mom) gives

```math
(550W-b')^2=(b')^2+1100c'.
```

Whenever the right side is a nonnegative square $v^2$, retain each of $(b'\pm v)/550$ that is a nonnegative integer. This gives 76 records $(r,u,\nu,h,W)$. Test $h+\rho\equiv1\pmod{2}$ and evaluate the proposed moments $`(h,k_2,k_3,k_4)`$ of $y$ at $t=h$. Require integral values, $`k_2\ge0`$ and $`0\le k_4\le9\cdot37^4`$. There remain 31 records, 29 in row zero and two in row one. They give 30 distinct moment vectors.

*Recovering the small sets.* For each vector take all integers of parity $h$ in $[-37,37]$, in decreasing order of absolute value, breaking ties arbitrarily. Start with $N=9$ and residual vector $`(h,k_2,k_3,k_4)`$. At each step either discard the next integer $v$ or select it, reducing $N$ by one and subtracting $(v,v^2,v^3,v^4)$ from the vector. When $N=0$ accept exactly the zero vector. If fewer than $N$ sites remain, reject the branch. When the largest remaining absolute value is $M$, also reject unless the current residuals satisfy

```math
0\le k_2\le NM^2,\qquad 0\le k_4\le M^2k_2 .
```

These inequalities follow termwise. Each subset has exactly one path through the choices, and the test of the residual vector proves both membership and completeness.

An algebraic test shortens this last computation. For $b\ge1$ form the symmetric set $`\{\pm b,\pm(b+2),\ldots,\pm(b+8)\}`$ and omit one of the four points of absolute value $b$ or $b+8$. If the resulting nine points realize the vector, they are its unique realization. Indeed the cost

```math
(v^2-b^2)(v^2-(b+8)^2)
```

is negative on the six inner sites of this parity, zero on the four endpoints and positive elsewhere. Its sum is fixed by $`k_2,k_4`$ and the cardinality. Equality with the minimum forces all six inner sites and three endpoints, and $h$ determines the omitted point. It suffices to try $1\le b\le29$ because each radius must occur. The test succeeds for the nine choices omitting $-b$ with $1\le b\le9$ and the ten omitting $-(b+8)$ with $2\le b\le11$. Of the other eleven vectors, the subset recursion gives ten with one solution each and one with none. The exceptional vector is $(6,564,216,70992)$. Finally a simultaneous sign change on the small sets converts the moments at $h$ to those at $-h$, since the odd moments change sign. Uniqueness applied to $\eta x$ gives $\eta x=y$. Form both $(r,u,\eta y,y)$ and $(r,u,-\eta y,-y)$ for each successful record and remove duplicates. There are 57 distinct quadruples. The calculation uses the moment equations only as necessary conditions for coverage. ∎

## 7.4 Forcing labels on the four rectangles

Write $\mathcal D=d\sqcup f$ and $\mathcal S=s\sqcup g$ for the two full lists in the present units. When counting distinct labels we distinguish the two directions. For $0\le k\le9$ put

```math
B_k=\{\pm(k+1),\ldots,\pm(k+10)\}.
```

All intervals in this subsection contain every integer between their endpoints.

<a name="lem-unequal-strip"></a>

**Lemma 7.3.** After an optional simultaneous negation of both coordinates there are $2\le k\le8$ and $`c\in\{k+1,-k-10\}`$ such that

<a name="eq-unequal-strip"></a>**(7.4)** *The two coordinate sets*

```math
\begin{aligned}
r\cup x &= B_k\setminus\{c\},\\
u\cup y &= B_k\setminus\{-c\},
\end{aligned}
```

<a name="eq-unequal-forced"></a>**(7.5)** *Forced diagonal labels*

```math
\begin{aligned}
[-9,7]\cup\{2c+9\}&\subseteq\mathcal D,\\
[-8,8]&\subseteq\mathcal S.
\end{aligned}
```

Moreover, if $8\notin\mathcal D$, both $2c+10$ and $-(2c+10)$ belong to $\mathcal S$.

**Proof.** Apply the following rule to the bipartite graph of $(r\times u)\cup(x\times y)$ with capacities $(9,11)$, and separately to that of $(r\times y)\cup(x\times u)$ with capacities $(10,8)$. Start with empty sets of forced vertices $I,J$ in the two directions. For capacities $(a',b')$ repeat the updates

```math
\begin{aligned}
I&\gets I\cup\{v:|N(v)\cup J|>b'\},\\
J&\gets J\cup\{w:|N(w)\cup I|>a'\}
\end{aligned}
```

until neither changes. Here $N$ denotes neighbours in the graph and each update ranges over the corresponding vertex class. If $v$ were absent, every neighbour would be required along with all of $J$. This proves the first rule by induction, and the second is identical with the directions exchanged. The process terminates because both graphs are finite. For each update the formal certificate gives a subset exceeding the opposite capacity by one.

Combine the two forced difference sets and the two forced sum sets. For each quadruple of Lemma [7.2](#lem-unequal-axes), test the following conditions in order, stopping at the first success.

1. Try both simultaneous signs, all $0\le k\le9$ and both choices of $c$. Check [(7.4)](#eq-unequal-strip) and [(7.5)](#eq-unequal-forced), using the forced sets for the inclusions. Also require the edges $(8,\pm(2c+10))$ in the first graph in the chosen orientation. These edges give the final implication in the lemma.
2. Test that $[-9,9]\cap(r\cup x)\cap(u\cup y)$ contains at least 18 integers and that at least 34 forced labels lie in $[-9,9]$.
3. Test that at least 34 forced labels are divisible by three.

Testing both simultaneous signs on each input gives the following counts.

| First successful test | Quadruples |
| :--- | ---: |
| 1 with $0\le k\le8$ | $9\cdot4$ |
| 1 with $k=9$ | 2 |
| 2 | 3 |
| 3 | 16 |
| Unclassified | 0 |

The third test contradicts Lemma [5.2](twenty-by-nineteen.md#lem-modthree). Doubling recovers the labels in an integral translate, and the optional reflections only exchange directions or change signs.

For the second test, at most four of the 38 entries are outside $[-9,9]$, so at least five of the nine matching queens have both entries in this interval. Their column coordinates in the present units are integers, since the original column parity agrees with that of $p$. By subtracting the difference from the sum and halving, all five columns lie in $[-9,9]$. They are distinct and occupied, but the second test leaves at most one available column there.

The first test also forces at least 34 labels in $[-9,9]$. If $k=0$ or $1$, then the only possible occupied columns of this parity there belong to $`\{-1,0,1,c\}`$, again too few. If $k=9$, either axis still has diameter at least 37 after one deletion from $`B_9`$. One of the original selected classes is odd, so is contained in $[1,73]$ and has diameter at most 36 in these units. This excludes $k=9$ and proves the assertion. ∎

## 7.5 The two possible centres

Return to board units. As in Proposition [6.4](equal-counts.md#prop-band4) let $`Z_A=\{\pm(A-18),\pm(A-16),\ldots,\pm A\}`$ and $`K=\{-16,-14,\ldots,16\}`$. We describe the result up to reflections of the translated coordinates. Negating the first coordinate exchanges the two label lists. Negating both coordinates negates both lists.

<a name="prop-unequal-band"></a>

**Proposition 7.4.** In the unequal case an integral translation and choices of coordinate signs give

```math
\begin{aligned}
X&=Z_A\setminus\{m\},& Y&=Z_A\setminus\{n\},\\
D&=K\sqcup D',& S&=K\sqcup S',
\end{aligned}
```

where $D',S'$ are two-entry lists. With $B=A-18$, $L=2A-18$ we may take $`m=n\in\{A,B\}`$. The two columns below give the possibilities in this orientation.

| | Even | Odd |
| :--- | :---: | :---: |
| $A$ | $24,26,\ldots,36$ | $23,25,\ldots,37$ |
| $D'$ | $`\{v,w\}`$ | $`\{L,-L\}`$ |
| $S'$ | $`\{\delta,-L\}`$ | $`\{v,-L\}`$ |
| Mod 4 | $v,w\equiv0$ | $v\equiv2$ |

Here $\delta=-18$ for $n=A$ and $\delta=18$ for $n=B$. In the even case the origin has original parities $(i,j)$, in the odd case $(j,i)$. The complementary sets $T,R$ each have size 18, are of parity opposite to $A$, and have between eight and ten entries in each of their two residue classes modulo four. All translated board coordinates have absolute value at most $76-A$.

**Proof.** Keep the orientation of Lemma [7.3](#lem-unequal-strip) for the moment. Write $`A_0=2k+20`$. Doubling the coordinates restores board units relative to the integral origin already obtained.

If $8\in\mathcal D$, use this origin and put $`A=A_0`$. The omissions are $h=2c$ and $-h$. The doubled differences contain $K$ together with $-18$ and $4c+18$, the last being $L$ for $`c>0`$ and $-L$ for $`c<0`$. The doubled sums contain $K$. Since $\mathcal S$ has eight odd entries, exactly eight doubled sums have residue two modulo four. All eight are accounted for by $K$. The other two entries beyond $K$ are thus divisible by four.

If $8\notin\mathcal D$, subtract one from the doubled column coordinates and add one to the doubled row coordinates. This increases differences by two and leaves sums fixed. Put

```math
\begin{aligned}
A&=A_0+\mathrm{sgn}(c),\\
h&=\begin{cases}A& c>0,\\ -(A-18)& c<0.\end{cases}
\end{aligned}
```

The two signs in this formula follow directly from the endpoints. For $c=k+1$, the positive column magnitudes now run from $2k+3$ to $2k+19$ in steps of two and the negative magnitudes from $2k+3$ to $2k+21$. For $c=-k-10$, the corresponding ranges are $2k+1$ to $2k+19$ and $2k+3$ to $2k+19$. The rows are the negatives of the columns. Thus the omissions are again $h,-h$.

The shifted differences contain $K$ from $[-9,7]$ and the entry $4c+20=\mathrm{sgn}(c)L$. The sums contain $K$ and both $L,-L$ by the last assertion of Lemma [7.3](#lem-unequal-strip). Of the 19 entries of $\mathcal D$, ten are odd. Hence ten shifted differences are divisible by four. Nine lie in the specified copy of $K$ and one is $\mathrm{sgn}(c)L$. The remaining entry has residue two modulo four. In both cases all counts remove just one copy of each specified entry, allowing repetitions in the original lists.

Finally negate the first coordinate to make both omissions $-h$, then negate both coordinates if $`h>0`$. This interchanges the two lists and multiplies both by $-\mathrm{sgn}(h)$, giving the table. Equivalently the unnormalized alternatives are obtained by the two independent sign choices on the axes. More explicitly let $\sigma=\pm1$ denote the initial column sign and $e=\pm1$ the simultaneous sign of Lemma [7.3](#lem-unequal-strip). With $\tau=0$ in the first case and $\tau=1$ in the second, the final origin in the original board is

```math
\bigl(\sigma(p+e\tau),\,q-e\tau\bigr).
```

Indeed the coordinates before the last reflections are $e(\sigma v-p)-\tau$ and $e(w-q)+\tau$ for an original square $(v,w)$. Thus the unit shift toggles both origin parities. The assertions for $T,R$ now follow from Lemma [6.1](equal-counts.md#lem-split4). On each selected axis at least one point of each sign has magnitude at least $A-2$. A board interval of diameter 74 containing such points lies in $[-(76-A),76-A]$. ∎

The two Lean steps used in the [final reduction](../lean/Queen75/Finish.lean) are [`Unequal.strips`](../lean/Queen75/UnequalBounds.lean), which recovers the pattern of vacant coordinates, and [`Unequal.Placed.restricted`](../lean/Queen75/UnequalRestricted.lean), which gives the restrictions needed for the integer inequalities. The [supplementary calculation](../lean/tools/unequal_checks.py) checks the finite lists and the moment equations.

---

[← The last profiles and the equal diagonal counts](equal-counts.md) · [Contents](README.md) · [Integer inequalities for the last two profiles →](integer-inequalities.md)
