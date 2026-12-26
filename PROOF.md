# A finite test and a density bound for the missing even values of A393562

26 December 2026 · [@sendtolele123-hub](https://github.com/sendtolele123-hub)

**Abstract.** We give a finite decision procedure for the even values omitted by [A393562](https://oeis.org/A393562), prove that their lower relative density among the positive even integers is at least $1-1/\sqrt{2}$, and determine the first occurrence of every odd value. This answers the mathematical question recorded by Hugo Pfoertner in [A393700](https://oeis.org/A393700) and gives a formula for [A393699](https://oeis.org/A393699). See the [reproduction guide and AI disclosure](README.md).

## 1. Counting the right squares

Let $A(n)$ count unit lattice squares in the first quadrant, including those adjacent to an axis, with at least one vertex strictly inside and another strictly outside $x^2+y^2=n$. Every lattice square has its interior in exactly one open quadrant. Reflection in the axes therefore makes this count one quarter of the full count. For a square with lower left corner $(x,y)$ in the first quadrant the criterion is

$$
x^2+y^2 < n < (x+1)^2+(y+1)^2 .
$$

Thus $A(0)=0$. For $n\ge1$ put $h=\lfloor\sqrt{n-1}\rfloor$ and let $R(n)$ be the number of ordered **positive** integer pairs on the circle. Then

$$
A(n)+R(n)=2h+1. \tag{1}
$$

Indeed, count all squares whose lower left corner is strictly inside. Subtract the squares whose upper right corner is inside or on the circle. Each of the subtracted squares was counted. The positive interior lattice points cancel. This leaves the $2h+1$ points strictly inside on the two nonnegative axes, with the origin counted once, less the positive boundary points.

**Formal version.** [Circles.lean](Circles.lean) defines the double sum. For fixed height $y$, let $c_n(y)$ be the least nonnegative $x$ with $x^2+y^2\ge n$. The function `cut` computes this by binary search. For $1\le y\le h$ the indicator `mark` at index $y-1$ is one exactly when $(c_n(y),y)$ is a boundary point. All these points have positive coordinates. [First.lean](First.lean), `row_identity` and `total`, prove (1) by telescoping the row counts.

## 2. Odd values and their first indices

For $m\ge1$, define $F(m)$ as the least $n$ with $A(n)=2m+1$. Then $F(0)=1$ and

$$
F(m)=m^2+2+\mathbf{1}_{\{m^2+2=x^2+y^2\text{ for some }x,y\ge1\}}. \tag{2}
$$

For $n\le m^2$ the result is too small by (1), with $n=0$ covered separately. At $m^2+1$ the boundary contains $(m,1)$. At $m^2+2$ the height is $m$, so (1) attains the desired maximum exactly when there is no positive representation. If there is one, reduction modulo 4 forces $m$ even. Thus $m^2+3$ is 3 modulo 4 and cannot be a sum of two squares. It is still at most $(m+1)^2$, as required. In particular $F(4)=19$, since $18=3^2+3^2$.

In fact every odd number greater than 1 appears at least twice. For even $m\ge4$ use $m^2+3,m^2+7$, and for odd $m\ge3$ use $m^2+2,m^2+6$. Each pair lies in $(m^2,(m+1)^2]$ and is 3 modulo 4. For $m=1,2$ take $(3,4)$ and $(6,7)$ respectively.

See [First.lean](First.lean), `first_index`, which proves both attainment and minimality, and [Odd.lean](Odd.lean), `odd_twice`.

## 3. A finite test for even values

For $n>0$, swapping the coordinates pairs all off-diagonal boundary points. A diagonal point occurs exactly for $n=2k^2$, $k\ge1$. By (1) these and only these indices have even counts. Put $V(k)=A(2k^2)/2$.

For every $0\le y<k$, the point $(k,y)$ lies strictly inside the circle. Let $x$ be the rightmost integer at height $y$ that is still strictly inside. Then $x\ge k>y$. The next point $(x+1,y)$ is on or outside the circle, so $(x+1,y+1)$ is strictly outside. This gives a counted square strictly below the diagonal in each of the $k$ rows. Reflection gives as many above it. Consequently

$$
V(k)\ge k,\qquad 2m\text{ occurs}\ \Longleftrightarrow\
\exists\,k\in\{1,\ldots,m\}\quad V(k)=m \quad(m\ge1). \tag{3}
$$

For example $A(2),A(8),A(18)$ are $2,4,8$. All later candidates give at least 8, so 6 is missing. The proof of (3) is in [Circles.lean](Circles.lean), `circle_bound` and `finite_test`.

## 4. A bound for the boundary correction

Fix $n\ge1$ and write $C=c_n(0)=h+1$. For any positive integer $t$ we claim

$$
R(n)t\le t+h+C+t^3. \tag{4}
$$

Order the positive boundary points by increasing $y$. Their $x$-coordinates decrease strictly. Call an endpoint separated if every earlier point differs by at least $t$ in at least one coordinate. The first point, if any, is separated. For consecutive members of the separated subsequence, the increase in $y$ plus the decrease in $x$ is at least $t$. The total of these changes is at most $h+C$, so the number of separated points times $t$ is at most $t+h+C$.

Every other point ends a chord with displacement $(-a,b)$ for integers $0<a,b<t$. No displacement can occur twice. Write the start as $(u+a,v)$ and the end as $(u,v+b)$. Equality of squared radii gives

$$
2au+a^2=2bv+b^2.
$$

With the same $a,b$ and a later endpoint, $u$ decreases and $v$ increases, which is impossible. Thus at most $t^2$ endpoints are left, proving (4). [Boundary.lean](Boundary.lean) counts possible displacements without assuming a particular choice when there are several short chords to one endpoint.

## 5. The lower density

Let $G(M)$ be the number of $m\in\{1,\dots,M\}$ for which no $n$ satisfies $A(n)=2m$. We prove

$$
\liminf_{M\to\infty}\frac{G(M)}M\ \ge\ 1-\frac1{\sqrt2}. \tag{5}
$$

Here is the explicit bound verified in [Density.lean](Density.lean). Take integers $0\le p\le q$, $q>0$, with $q^2<2(q-p)^2$. Put $a=q-p$, $s=3q^2$, $t=4s$. For **every** $M\ge 2t+t^3$ we have $pM\le qG(M)$.

Suppose $V(k)\le M$ with $k\ge1$. Then $k\le M$ by (3). Set $n=2k^2$, so that $C\le2M$ and $n\le C^2$. From (1) we have $2C=2V(k)+1+R(n)$. Using (4),

$$
2Ct\le 2Mt+2t+h+C+t^3\le 2Mt+5M\le 2Mt+8M .
$$

Since $t=4s$, this implies $sC\le(s+1)M$. Also,

$$
(s+1)^2q^2=s^2q^2+(2s+1)q^2\le s^2(q^2+1)\le 2s^2a^2.
$$

The first inequality uses $2s+1\le3s$ and $s=3q^2$. The second uses the strict integer inequality on $q^2$. It follows that

$$
2(skq)^2\le(sCq)^2\le((s+1)Mq)^2\le 2(saM)^2,
$$

so $kq\le aM$. Every attained half-value up to $M$ must therefore come from one of at most $\lfloor aM/q\rfloor$ indices. Different indices may give the same value. Counting distinct attained values gives $G(M)\ge M-\lfloor aM/q\rfloor$, as claimed.

For $0\le p/q\le1$, the condition $q^2<2(q-p)^2$ is precisely $p/q<1-1/\sqrt{2}$. The theorem `liminf_cut` states the eventual bound for every such rational. This is the rational-cut characterization of (5), with no floating point approximation. It does not imply equality or convergence.

## 6. Computations

For every $1\le m\le2319$, (3) gives a decision that rules out all larger indices as well. The [table](data/a393700-1000.txt) contains the 1000 missing half-values in that interval. The 500th is 1166 and the 1000th is 2319. The distinction between $m$ and $2m$ matters here.

[CheckTable.lean](CheckTable.lean) uses `native_decide` for the large finite comparison. All general proofs above are separate from this computation. The [verification instructions](README.md) include an independent integer implementation and comparisons with the published b-files.
