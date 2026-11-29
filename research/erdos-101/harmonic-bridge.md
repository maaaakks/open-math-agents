# Compatible cross-ratios on balanced triangles

Let $Q,C,T,B$ be disjoint sets of at most $n$ marks each in the real projective plane, with at most four marks on any line in their union. Retain lines each carrying one mark from each set. A shadow triangle $(q,c,t)$ has its three sides in that family. Consider noncollinear shadow triangles whose pivots $b_1,b_2,b_3\in B$, on $qc,qt,ct$ respectively, are collinear.

On $qt$, use the projective coordinate in which $q=0,t=1,b_2=\infty$, and let $r_2$ be the coordinate of the fourth mark $c_1\in C$. On $ct$, use the coordinate in which $c=0,t=1,b_3=\infty$, and let $r_3$ be the coordinate of the fourth mark $q_1\in Q$. The number of these triangles satisfying $r_2=r_3$ is $o(n^3)$. Their common value may vary between triangles. In particular, the condition holds when the true quadruples on both sides are harmonic and $t$ is the midpoint of the $Q,C$ marks in the coordinate with the pivot at infinity.

Suppose instead there are at least $\delta n^3$ such triangles for fixed $\delta>0$. Fix $b_1$ carrying at least $\delta n^2$ triangles. For each $b_2$, the line $b_1b_2$ has at most two other marked points. The modal choice of $b_3$ for each $b_2$ keeps at least $(\delta/2)n^2$ triangles. Each pair $(q,b_2)$ specifies at most one triangle, since the two true lines through $q$ and $b_1,b_2$ specify $c,t$.

Choose a projective chart with $b_1$ at infinity in horizontal direction $u=(1,0,0)$ and with all other marks finite. For a finite mark $a$, write $p_a=(a_x,a_y,1)$. We have $p_c-p_q=su$, where $s=s(q)\ne 0$, and $p_{b_2}-p_{b_3}=\beta u$, where $\beta=\beta(b_2)\ne 0$. Define in the affine space $\mathbb R^3$

$$
X=p_q/s,\qquad V=p_{b_2}/\beta,\qquad X'=X+u,\qquad V'=V-u.
$$

Their projective directions are $q,b_2,c,b_3$ respectively. The intersection of the lines $qb_2$ and $cb_3$ has representative $X+V=X'+V'$. For the common coordinate $r=r_2=r_3$, the two fourth marks have representatives $X+rV$ and $X'+rV'$. Thus the affine point

$$
Z=\frac{X+rV}{1-r}
$$

lies on the affine line through $X$ and $-V$, with direction $[X+V]=t$, and $Z+u=(X'+rV')/(1-r)$. The directions of $Z,Z+u$ are precisely $c_1,q_1$.

For a fixed $c_1$ there are at most two possible $q_1$, since the line $c_1b_1$ contains $c_1,b_1,q_1$ and at most four marks. The directions $c_1,q_1$, which are distinct, uniquely determine $Z$ from $Z\in\mathbb R p_{c_1}$ and $Z+u\in\mathbb R p_{q_1}$. There are at most $2n$ distinct points $Z$. The sets of $X$, $-V$, and directions $t$ have at most $n$ marks each.

The projective projection from the affine origin maps the lifted marks back to their four disjoint original roles and has fibers of size at most two. Any lifted line that avoids the projection centre projects injectively to a line, so the lifted set inherits the collinearity cap. Distinct pairs $(q,b_2)$ give distinct lines because their images are distinct true $qt$ carriers. The lifted family therefore has positive density, three finite roles and one direction role. This contradicts the [exclusion of a single role at infinity](iteration-14/single-pivot-14.txt).

This is a paper argument. Its hypothesis selects triangles with collinear pivots and compatible cross-ratios. The general Erdős 101 problem remains open.
