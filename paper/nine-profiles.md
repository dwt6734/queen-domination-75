# The nine vacancy profiles

[Contents](README.md) · [Paper (PDF)](../Queen75.pdf) · [Lean guide](../docs/proof-guide.md)

## 3.4 Reflected extensions and the fourth-order obstruction

Return to centred coordinates and take all parities in this frame unless otherwise specified. For each axis record the occurrences after the first on every occupied line, in a list $r$. If the vacant set $U$ on that axis is enlarged by reflection, append each new point to $r$ once. With $Q$ the list of queen coordinates on that axis, multiset addition gives

<a name="eq-profile-book"></a>**(3.6)** *Coordinate sums with repetitions*

```math
\begin{aligned}
|r|&=|U|-37,\\
P(Q)+P(U)&=P(r),\\
N(Q)+N(U)&=35150+N(r).
\end{aligned}
```

An adjoined point need not lie on the board. If $U$ is symmetric about $t$ and the corresponding reflection interchanges the labels, then $P(Q)=38t$ and $P(r)=(38+\vert U\vert )t$. We use two consequences.

First, if $m\ge39$ and one row class has 20 elements, the column classes both have size at least 19. Reflecting the rows against each class gives the same integral centre $b$ and permits closing the entire row set. By perimeter this closure has at most 38 members since $39+39$ would be tight with odd side counts. A symmetric 37-set would contain $b$ and hence put all $m$ columns into the 38 labels at that row. Thus it has size 38. For $n=37$ the added row would be $76b$, whose preimage $-74b$ is on the board, so $b=0$, making the added point its own reflection. For $n=38$ the repeated row is $76b$, again forcing $b=0$. In particular for $(m,n)=(40,38)$ the rows and, after horizontal centring, the labels are symmetric. Indeed Lemma [3.2](colour-balance.md#lem-profile-reflect) on the whole product gives horizontal symmetry, possibly about a half-integer. Formula [(3.5)](colour-balance.md#eq-profile-wide) applies with $k=38$. The gap $g$ is a positive multiple of $1/2$ and $74g\le148$ by the label span. An integral gap would put all columns in one parity by [(3.5)](colour-balance.md#eq-profile-wide), impossible. For $g=1/2$ each queen row has magnitude at most 18, and for $g=3/2$ each is divisible by three, by adding the two labels. In either case row 37 is vacant, forcing $B\ge37$ while $`B<A\le37`$.

Second, suppose the rows split $19+19$ and one column class has size 20. Reflecting it against each row class gives the same integral centre $t$. Let $M$ be the size of the full column closure. It is at most 40, and the selected 20 columns are unchanged. For $`M<40`$ equation [(3.6)](#eq-profile-book) forces $t=0$. Indeed each of the $M-37$ entries of $r$ is in $[-37,37]$ or reflects into it. For $M=39$ with two added points and $\vert t\vert =1$ the sum $77t$ is impossible by their common parity, and the other bounds follow by absolute values. For odd $M$ column zero forces the common label list to be exactly the 38 vacant rows. The extreme rows $\pm37$ must be vacant since a queen row is a midpoint of two such labels. For each selected column $x$, necessarily nonzero, the extreme rows give $\mathrm{sgn}(x)37-x$ as a vacant row. If 37 is absent from the closure this injects 20 columns into one class of 19 rows. If 37 is present, applying the cover at that column to the new rows forces $-x$ to be vacant for $`\vert x\vert <37`$, and $\pm37$ already are. This gives the same contradiction. For $M=38$ the correction is zero, so the single entry of $r$ is a true repeat. This leaves $m=38$ and the repeated column is zero.

<a name="lem-profile-quartic"></a>

**Lemma 3.6.** The case $M=40$ in the second construction is impossible, including a grid of 40 original vacant columns.

**Proof.** Write $`U_i,V_j`$ for the column and row classes after translating columns by $-t$, retaining parity indices from before translation. Let $`L_{i+j}`$ be the common list covering $`U_i\times V_j`$. Both column sizes are 20 by perimeter on the parity rectangles and tight parity. Put

```math
\begin{gathered}
(a,b,c,d)=(P(V_0),P(V_1),P(L_0),P(L_1)),\\
z=a-b,\quad w=c-d,\\
q=19N(V_0)-a^2 .
\end{gathered}
```

The first-order identity on the tight full rectangle gives $a+b=c+d=v$, say. The repeated row is $2v$, so $\vert v\vert \le18$, and $v$ is odd from the row split. The three entries of $r$ have sum $78t$. By the board bounds on each entry or its preimage, $\vert t\vert \le1$ and $0\le R=N(r)-78t^2\le4300$. For instance at $t=1$ they lie in $[0,39]$ and their squares sum to at most $39\cdot78$.

For each small rectangle, [(2.2)](interpolation.md#eq-interpolation) at order two gives

<a name="eq-prof-local"></a>**(3.7)** *The second moment on a small rectangle*

```math
\begin{aligned}
19N(U_i)={}&19N(V_j)-P(V_j)^2\\
&+20(P(L_{i+j})-P(V_j))^2 .
\end{aligned}
```

Thus $`19N(V_1)-b^2=q`$, giving $19\mid zv$ and $19\mid z$. The same identity modulo 19 gives $19\mid cd$. Write $`X=\sum N(U_i)`$, $`Y=\sum N(V_j)`$, $`L=\sum N(L_i)`$. Summing and using the full order-two identity and [(3.6)](#eq-profile-book) gives

```math
\begin{aligned}
19X&=2q+10(w^2+z^2),\\
38Y&=4q+v^2+z^2,\\
20L&=703X-740Y+20v^2,\\
X+Y+L&=70300+R+4v^2 .
\end{aligned}
```

Elimination yields

<a name="eq-profile-aggregate"></a>**(3.8)** *The aggregate relation*

```math
\begin{aligned}
&6q+7230w^2+6870z^2\\
&\qquad=380(70300+R)+1500v^2 .
\end{aligned}
```

Since $`0\le q\le19^2\cdot37^2<500000`$, these identities give $5\mid q$, $`\vert z\vert \in\{19,57\}`$, $\vert w\vert \le73$, $v\equiv\pm w\pmod{38}$ and $4q+w^2\equiv0\pmod{19}$.

The fourth-order relation is

<a name="eq-profile-quartic"></a>**(3.9)** *The fourth-order relation*

```math
\begin{aligned}
&14300h^2=3(-q+30w^2+90z^2)\\
&\qquad{}\times(331q-55530w^2+15810z^2),
\end{aligned}
```

where $`h=19(N(L_0)-N(L_1))-vw`$. We specify the elimination for reproducibility. Rescale by $x\mapsto38x$, $y\mapsto38y-v$, $\ell\mapsto38\ell-v$. The column square sums are $76q+380(w\mp z)^2$ and both row square sums are $76q+19z^2$. The label square sums $u,p$ satisfy

```math
\begin{aligned}
5(u+p)={}&-1406q+133570w^2\\
&+126540z^2,\\
u-p={}&76h.
\end{aligned}
```

In [(2.2)](interpolation.md#eq-interpolation) use the pairs $(r,\vert U\vert -1-i)=(3,18),(4,16),(4,18)$ on each small product and $(4,36),(4,38)$ on the full product. Substitute the displayed moments, zero odd column moments and the scaled first moments $\pm19z,\pm19w$ for rows and labels. These 14 equations are linear in the remaining third and fourth power sums. Eliminating them gives [(3.9)](#eq-profile-quartic). The coefficient expansion is checked in [`HighMoments`](../lean/Queen75/HighMoments.lean), the polynomial cancellation in [`Eliminate`](../lean/Queen75/Eliminate.lean), and its application to extended products in [`AbstractQuartic`](../lean/Queen75/AbstractQuartic.lean).

For completeness, [`QuarticEnd`](../lean/Queen75/QuarticEnd.lean) first bounds the left side of [(3.8)](#eq-profile-aggregate) between $380\cdot70300$ and $380\cdot76300$. With $w$ odd and $19\nmid w$, the pairs $(\vert z\vert ,\vert w\vert )$ are confined to

```math
\begin{gathered}
(19,55),(19,59),\\
(57,j)\quad (j=15,17,21,23,25,27,29).
\end{gathered}
```

Modulo 11 and 13 at least one of the two factors in [(3.9)](#eq-profile-quartic) must vanish. Together with the congruences modulo 5 and 19 this gives at most four classes of $q$ modulo 13585. For each, test its least nonnegative representative plus $13585i$, $0\le i\le36$, against the preceding bounds and require the right side divided by 14300 to be a nonnegative integer and a square modulo $81,143,31$. The only possible triples $(\vert w\vert ,q,\vert v\vert )$ are $(23,145080,15)$, $(25,153720,13)$ and $(27,163080,11)$, all at $\vert z\vert =57$. Equation [(3.8)](#eq-profile-aggregate) gives $R=-94,2090,4406$, respectively. In the middle case subtract $26t$ from each entry of $r$. The resulting zero-sum triple has square sum $2090-1950t^2\equiv15\pmod{25}$, impossible by the same argument modulo 5 as in Lemma [3.1](occupied-parities.md#lem-profile-orthodox). ∎

## 3.5 Deleting one row from a square

The next argument is used twice. Suppose $Z$ is a symmetric set of 20 even columns of magnitude at most 36, $R$ has 19 rows of one parity and a common set $H$ of 19 labels covers $Z\times R$. Both column residues modulo four have positive even sizes, by the diameter and symmetry. Against a fixed row residue the two column residues use complementary parts of $H$. Adding their perimeter bounds gives at most eleven rows in that residue, and equality would require tightness on two odd-sided rectangles. Thus the rows split $10+9$. Choose the column residue served on the ten rows by at most nine labels. Its size is at most ten. The other column residue, served on the nine rows by the same labels, has size at most eleven, hence at most ten. Both sizes are ten and this part of $H$ has size nine.

Apply Lemma [3.2](colour-balance.md#lem-profile-reflect) on the ten-row square. After subtracting its row centre $q$, the nine labels are symmetric. The other nine rows can now be closed under reflection using those same labels. The closure has size at most ten and excludes zero, since that would require ten labels. Thus it too gives a square. After translating all rows and labels by $-q$ we obtain $`R=Z\setminus\{h\}`$, with $q$ of the original row parity.

There is no presumption that the translated $H$ is symmetric. Put $B=H\cap(-H)$. First $0\in H$, since otherwise $H=2R$ by the cells $(r,r)$. All labels would then be divisible by four, whereas a row and column of different residues would require a label congruent to two. For $`x,y\in Z\setminus\{\pm h\}`$, the four tests at $(x,\pm y),(y,\pm x)$ force one of $y-x,y+x$ into $B$. Thus $\vert B\vert \ge17$. If $B$ covers the square then $B=H$. Otherwise take a failure at $(h,x)$, necessarily $x\ne\pm h$. The tests at $(h,\pm x),(x,-h)$ force $x-h,-x-h\in H\setminus B$. This exhausts the two remaining spaces, so every failure involves the same pair of radii. Adjoining either label and its negative to $B$ gives a full square cover.

Consequently Lemma [3.3](colour-balance.md#lem-profile-radii) supplies a finite list of triples $(Z,h,H)$. For each even $Z$ take each symmetric solution and all choices $h\in Z$. For an ordered pair of solutions $K,K'$ on that $Z$, take $u\in K\setminus K'$ and $v\in K'\setminus K$ with $`u<v`$, and include

```math
\begin{aligned}
h&=-(u+v)/2,\\
H&=(K\setminus\{-u\})\cup\{v\}.
\end{aligned}
```

This list of 528 entries may overcount. Its completeness follows from the two completions just proved ([`FortySym`](../lean/Queen75/FortySym.lean), [`FortyH`](../lean/Queen75/FortyH.lean), [`LiftRectangle`](../lean/Queen75/LiftRectangle.lean)).

<a name="lem-profile-mixed"></a>

**Lemma 3.7.** A split $19+19$ on one axis precludes a class of size 20 on the other.

**Proof.** By the reflection and fourth-order arguments we need only treat 38 actual columns symmetric about zero and the repeat at zero. The two colours each have zero column sum and thus even numbers of queens in odd columns. If these even numbers are $a,b$ for colours 0 and 1, the number in odd rows is $a+19-b$, either 19 or 20. Thus $a=b$. Since the repeated column is even, $a+b$ is 18 or 20, so $a=b=10$. Thus the even vacant columns $Z$ have size 20, the odd ones $W$ size 18. Apply the deletion argument separately to the two row classes. Denote their centres by $q,p$, the deleted rows by $h,k$ and the shifted label sets by $H,J$. Write $d=p-q$, so $d$ is odd and $\vert d\vert \le73$ since each centre lies in $[-37,37]$.

For the repeated row $r$ put $s=p+q$. Summing the row and label sums gives $r$. Expanding their squares in [(3.6)](#eq-profile-book) and discarding $r^2-sr+19s^2\ge0$ yields

```math
\begin{aligned}
&70300\le 3N(Z)+N(W)+N(H)+N(J)\\
&\qquad{}-h^2-k^2+19d^2\\
&\qquad{}+d\big((P(J)-k)-(P(H)-h)\big).
\end{aligned}
```

For each positive radius $w$ of $W$ the two cross products require

```math
\begin{aligned}
\{z+d\pm w\}\cap H&\ne\varnothing\quad(z\in Z\setminus\{k\}),\\
\{z-d\pm w\}\cap J&\ne\varnothing\quad(z\in Z\setminus\{h\}).
\end{aligned}
```

For each pair of triples sharing $Z$ and each odd $d$ in the range, retain the passing odd $w$ from 1 to 37. Reject fewer than nine radii, or any two surviving rows more than 74 apart. Twice the sum of the nine largest remaining squares bounds $N(W)$. Every remaining choice fails the displayed inequality. The check in [`LiftTest`](../lean/Queen75/LiftTest.lean) groups equal label sets, first permitting one unspecified failure in each test and replacing $-h^2-k^2+d(h-k)$ by $d^2$. Only failures of this weaker exclusion require the specified deletions. The implications for the actual radii and energy are proved in [`LiftMasks`](../lean/Queen75/LiftMasks.lean) and [`LiftMass`](../lean/Queen75/LiftMass.lean), and [`LiftBoth`](../lean/Queen75/LiftBoth.lean) checks all grouped pairs. ∎

## 3.6 The two cases with three repetitions

We state one exclusion for abstract sets, since it will also apply to a product enlarged by a reflected column.

<a name="lem-profile-forty"></a>

**Lemma 3.8.** Let $Z,W,R,T$ be sets in $[-37,37]$ of respective sizes $20,20,19,18$ and parities even, odd, odd, even, with $Z,W$ symmetric. Let $H,J$ be sets of 19 odd and 19 even labels, respectively, in $[-75,75]$. Suppose $H$ covers $Z\times R$ and $W\times T$, and $J$ covers $W\times R$ and $Z\times T$, each using the same set in both directions. Then one cannot have both

```math
\begin{gathered}
P(R)+P(T)+P(H)+P(J)=0,\\
\sum_{U\in(Z,W,R,T,H,J)}N(U)\ge70300 .
\end{gathered}
```

**Proof.** Translate $R,T,H,J$ by $-q$ using the deletion argument on $Z\times R$, and keep their names for the translated sets. Now $q$ is odd, $`R=Z\setminus\{h\}`$ and $(Z,h,H)$ is on the 528-entry list. The square-sum lower bound increases by $75q^2$. Put $u=P(J)+h$ and $s=P(H)$, $t=P(T)$. The local equation [(3.7)](#eq-prof-local) on $W\times R$ and the sum condition give

```math
\begin{aligned}
19N(W)&=19N(Z)+20(u^2-h^2),\\
75q&=2h-s-u-t .
\end{aligned}
```

The order-two equation on the entire $40$ by $37$ product eliminates $N(J)$ from the lower bound. In the normalization of [`FortyMoment`](../lean/Queen75/FortyMoment.lean) and [`FortyK`](../lean/Queen75/FortyK.lean), the result is

```math
\begin{aligned}
&20(70300+75q^2)\\
&\quad\le 3N(Z)+723N(W)\\
&\qquad{}+720h^2-720N(T)\\
&\qquad{}-740(s+u-t)^2\\
&\qquad{}+20(s+u-h)^2 .
\end{aligned}
```

For reproducibility, take the largest magnitude $`m_*`$ on $W,T$, an odd integer from 19 to 73. If a row $`v=\pm m_*`$ attains it, the ten positive column radii must come from $\vert v-\ell\vert$ for $\ell\in H$. Otherwise a column of magnitude $`m_*`$ must cover all 18 rows strictly inside this radius. Zero cannot serve, and each nonzero $\ell\in H$ gives only the row $`\ell-\mathrm{sgn}(\ell)m_*`$. Since $0\in H$, all 18 such rows are necessary. In both alternatives retain ten odd radii at most $`\min(37,m_*)`$ consistent with the required rows. Take every odd row of magnitude at most 73 covered at all ten radii by $H$. The limits follow from $\vert q\vert \le36$ since 19 shifted rows occupy both signs of $Z$ apart from one deletion. This proves coverage of the options tested by [`FortyExtreme`](../lean/Queen75/FortyExtreme.lean).

Test both integral square roots for $u$ in the first identity, all 18-subsets of the allowed rows, the congruence $2h-s-u-t\equiv75\pmod{150}$, and the preceding inequality. The bounded routines in [`FortyFinalDefs`](../lean/Queen75/FortyFinalDefs.lean) return no certificate on an unhandled size. The remaining patterns belong to the 30-entry table in [`FortyPatterns`](../lean/Queen75/FortyPatterns.lean). Each cell $(x,y)$ of either product served by $J$ requires one of $y-x,y+x$. A collection of disjoint such pairs requires as many distinct labels. A label is forced if forbidding it and deleting it from the pairs would exceed the remaining budget. In 28 patterns the matching certificates exceed 19, and in two they force 19 labels with sum different from $u-h$. The checks of the pairs in [`FortyMatching`](../lean/Queen75/FortyMatching.lean) are separate from the covering of all arithmetic alternatives by the four `FortyPass` modules. ∎

### Forty columns and 37 rows

By the row extension argument this has split $(20+20)\times(19+18)$. Let $a,b$ be the column centres supplied by the 19 rows $R$ and let $T$ denote the other 18 rows. The full reflection is about $(a+b)/2$. If $a+b$ is even, it preserves each column class, so $a=b$. If it is odd, it exchanges them. The two separately centred column classes then coincide. To see that the shifted labels also coincide, denote the difference and sum lists for the two products with $R$ by $`D_i,S_i`$. The full reflection gives $`S_{1-i}=D_i+(a+b)`$ since the two original label parities differ. Together with $`S_0=D_0+2a`$ and $`S_1=D_1+2b`$ this gives a common shifted set $H$. For the products with $T$ the shifts are interchanged. The union of the two resulting column sets has size at least 21, since each has size 20 and their means are $a-b,b-a$. Thus $H$ serves both the common 20 columns against $R$ and at least 21 columns against $T$, and [(3.6)](#eq-profile-book) gives $P(R)+P(T)+2P(H)=0$.

Reflect the 18 rows against 21 columns. For this particular dimension the proof of Lemma [3.2](colour-balance.md#lem-profile-reflect) works with $a=18$, $k=19$, $1\le r\le19$ in its rank test. Use $`Q_0`$ at order one, even orders and order 19, except $`Q_2`$ at order four. Use the two-row determinant at all remaining orders ([`FortyShort`](../lean/Queen75/FortyShort.lean)). Thus $T,H$ are symmetric about a common centre $c$, integral since $\vert H\vert =19$. Now $P(R)=-56c$. Reflecting $R$ can add at most one row by perimeter. If a new row $2c-y$ is added, then $-56c+2c-y=20c$, so $y=-74c$, forcing $c=0$ and $y=0$, which was already present. Without a new row we have $19c=-56c$, so again $c=0$. Now $0\in R$ puts all 20 columns in the symmetric set $H$, impossible.

We therefore have $a=b$. The three repeated column occurrences sum to $78a$, so $\vert a\vert \le1$. The queen column sum $38a$ is even. Since the total coordinate sum has parity $`g_1\bmod2`$, and the rows have no repeats, the 19 vacant rows are odd. Centre the columns at $a$ and order them by their new parity. The two lists have no internal repetitions by perimeter on the $20$ by $19$ rectangles, since each is common to both directions after shifting. Equation [(3.6)](#eq-profile-book) gives the sum condition of Lemma [3.8](#lem-profile-forty). The square sums of the common label sets equal the total queen coordinate energy by the parallelogram identity. The full translated board axes cost at least $70300$, and the repeated entries add nonnegative squares. This contradicts that lemma.

### Thirty-nine columns and 38 rows

The only split by Lemma [3.7](#lem-profile-mixed) is $(20+19)\times(20+18)$. The row extension argument puts the repeated row at zero. Centre the 20 columns and use the sign convention $x-y,x+y$ in this paragraph. The two classes of size 20 become a common set $Z$ by Lemma [3.2](colour-balance.md#lem-profile-reflect). Denote the other 19 columns by $T$ and the other 18 rows by $R$. The latter are symmetric. A symmetric label set $K$ serves $Z\times Z$ and $T\times R$, and a second set $H$ serves $T\times Z$ and $Z\times R$. Both have 19 distinct entries. The energy bound is

```math
\begin{aligned}
&2N(Z)+N(T)+N(R)\\
&\quad{}+N(K)+N(H)\ge70300 .
\end{aligned}
```

Indeed the two label sets again count the queen coordinate energy and the two repeated column occurrences contribute nonnegative squares after translation.

For each of the 88 choices of $(Z,K)$ put $`M=\max_{t\in T}\vert t\vert`$. We have $18\le M\le55$ by parity spacing and diameter, since $\max Z\ge19$. If any row magnitude exceeded $M$, the nine positive label magnitudes in $K$ would have to serve at least ten distinct column magnitudes, each label serving at most one. Thus the nine positive row radii occur in the ten-entry list $`(\vert M-k\vert )_{k\in K,\ k\ge0}`$. Delete one occurrence in every possible way, retaining nine distinct positive radii at most $\min(M,37)$. The candidates for $T$ now have parity opposite $Z$, magnitude at most $\min(M,74-\max Z)$ and must meet every row of $R$ using $K$.

The certificate check in [`NineteenFilter`](../lean/Queen75/NineteenFilter.lean) rejects insufficient column magnitudes and tests disjoint pairs of required magnitudes for $H$. Ten pairs with disjoint nonzero magnitudes require twenty distinct signed labels, using both signs of $Z$. The remaining possibilities are contained in a list of 72 entries, before the diameter restriction. On each entry the proof trees of [`NineteenHProof`](../lean/Queen75/NineteenHProof.lean) test disjoint pairs and forced choices as above, or check both branches of an uncovered pair $`\{z-r,z+r\}`$. With 18 labels selected, the $19$ by $20$ product cannot yet be covered by perimeter. For each possible column inspect its first uncovered cell, if any. The union of these two-element requirements contains the last label of any actual solution. For each completion keep the columns covered at every $z\in Z$. If at least 19 remain, bound $N(T)$ by the 19 largest squares among them. Equivalently for any threshold $c$ use

```math
N(T)\le 19c^2+\sum_{\text{remaining }t}\max(0,t^2-c^2)
```

with $c$ the nineteenth largest magnitude. All terminal cases fail the count or energy test, as checked in [`NineteenCheck`](../lean/Queen75/NineteenCheck.lean), [`NineteenTails`](../lean/Queen75/NineteenTails.lean) and [`NineteenEnd`](../lean/Queen75/NineteenEnd.lean).

<a name="prop-profile-nine"></a>

**Proposition 3.9.** Up to transposition and writing the larger parity count first on each axis, the vacancy profile must be one of the following nine.

| $m+n$ | Columns | Rows | Proof |
| ---: | :---: | :---: | :--- |
| 76 | $(20, 19)$ | $(19, 18)$ | [§4.2](excess-occurrences.md#prop-middle-rect) |
| 76 | $(20, 18)$ | $(20, 18)$ | [§4.1](excess-occurrences.md#prop-middle-double) |
| 76 | $(19, 19)$ | $(19, 19)$ | [§4.3](excess-occurrences.md#prop-middle-equal) |
| 75 | $(20, 18)$ | $(20, 17)$ | [§4.1](excess-occurrences.md#prop-middle-double) |
| 75 | $(20, 18)$ | $(19, 18)$ | [§5](twenty-by-nineteen.md#prop-third) |
| 75 | $(19, 19)$ | $(19, 18)$ | [§§6–8](equal-counts.md) |
| 74 | $(20, 17)$ | $(20, 17)$ | [§4.1](excess-occurrences.md#prop-middle-double) |
| 74 | $(20, 17)$ | $(19, 18)$ | [§5](twenty-by-nineteen.md#prop-third) |
| 74 | $(19, 18)$ | $(19, 18)$ | [§§6–8](equal-counts.md) |

**Proof.** A total of 78 requires even side counts, so only $(40,38)$ could occur by Proposition [3.4](colour-balance.md#prop-profile-balance). We have excluded this and both possibilities at 77. At 76, a $39$ by $37$ product cannot have 20 rows of one parity by the row extension argument. At 76 and 75, Lemma [3.7](#lem-profile-mixed) excludes $19+19$ opposite a class of 20. The entries now follow by listing the splits with both parts between 17 and 20. In particular the total number of repetitions, $m+n-74$, is at most two. This is the implication formalized in [`nine_cases`](../lean/Queen75/NineCases.lean). ∎

---

[← Reflection and colour balance](colour-balance.md) · [Contents](README.md) · [The common square and two excess occurrences →](excess-occurrences.md)
