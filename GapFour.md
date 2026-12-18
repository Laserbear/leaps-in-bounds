# Books whose page counts differ by four

## Statement

Let $s\ge5$ and put $N=4s-7$. A red-blue colouring of $K_N$ avoiding both a red $B_{s-4}$ and a blue $B_s$ can exist only for $s=70$. In that case the red graph would be strongly regular with parameters $(273,136,65,70)$. Conversely, any such graph works.

In particular
$$
R(B_{s-4},B_s)\le4s-7 \quad (s\ge5,\ s\ne70).
$$
Existence of the exceptional strongly regular graph is a separate question. The public [strongly regular graph table](https://aeb.win.tue.nl/graphs/srg/srgtab251-300.html) lists that case as unresolved.

This argument extends the degree and common-neighbour methods used in [Dai and Lin](https://arxiv.org/abs/2606.07214) and [Kalfus and Lidický](https://arxiv.org/abs/2606.05629). The [December registry proof by NeoKazuya](https://github.com/daniel-munro/leaps-in-bounds/blob/0663039f52af9aaa795ac1ba34be2afeb3bd437f/formal/LeapsInBounds/Proofs/BookRamseyGap34.lean) covers even $s$ when $4s+9$ has a prime divisor other than 17. It also covers the distinct gap-three question when $s-1$ is nonsquare.

For $s=13$ the upper bound is 45. A [44-vertex coloring](lean/BookExtension/GraphOrbit9S13N44.lean) attains the matching lower bound. The [combined result](lean/BookExtension/ThreeValues.lean) proves the least-order statement.

## An identity with nonnegative terms

Put $k=2s-4$, so $N=2k+1$. Let $A$ be the red adjacency matrix. Let $D_{ij}$ be zero on the diagonal and, off it, the unused number of pages on the edge $ij$ of its own colour. The allowed caps are $s-5$ for a red spine and $s-1$ for a blue spine. Thus $D$ is symmetric, integral and entrywise nonnegative. Write $\mathbf 1$ for the all-ones column and $J=\mathbf1\mathbf1^\top$. Define
$$
x=A\mathbf1-(k-1)\mathbf1,\quad X=\sum_i x_i,\qquad Y=\sum_i x_i^2,\qquad b=D\mathbf1,
\quad S=J-I-2A,\quad M=S-2I-2\operatorname{diag}(x).
$$
All powers of vectors below are entrywise. For a red edge $ij$, $(A^2)_{ij}=s-5-D_{ij}$. For a blue edge it is $s-2+x_i+x_j-D_{ij}$ by inclusion-exclusion. On the diagonal it is $k-1+x_i$. Substitution gives
$$
M\mathbf1=-4x,\quad
M^2=(N+4)I-J+4\operatorname{diag}(x^2+2x)-4D.
$$
Apply the second identity to $\mathbf1$, then sum the coordinates of the resulting formula for $b$. This yields
$$
Mx=b-(\mathbf1+x)^2,\qquad b=\mathbf1-x^2+Sx,\qquad \sum_i b_i=N+2X-3Y.
$$
Set $c_i=1+Y-2x_i^2-b_i$. It is nonnegative since it equals
$\sum_{j\ne i}(x_j^2-S_{ij}x_j)$ and every $x_j$ is integral.

Expand $\|Mx\|^2=x^\top M^2x$, obtaining
$$
\sum_i b_i^2=N+(N-8)Y-X^2+\sum_i(3x_i^4+4x_i^3+4b_ix_i+2b_ix_i^2)-4x^\top D x.
$$
Collecting terms using $\sum b_i=N+2X-3Y$ gives
$$
\begin{aligned}
0={}&(Y-X)(Y+X)+2\sum_{i,j} D_{ij}(x_i-x_j)^2\\
 &+\sum_i\left(7x_i^2(x_i^2-1)+2b_ix_i(x_i+1)
       +(b_i+2x_i(x_i-1))c_i\right).
\end{aligned}
$$
Every term is nonnegative. Hence either all entries of $x$ belong to $\{0,1\}$ or all belong to $\{0,-1\}$. Also $D_{ij}=0$ when $x_i\ne x_j$. The case $x=0$ is impossible because $N$ and $k-1$ are both odd.

## Nonnegative deviations

Let $U$ be the vertices with $x_i=1$ and $h=|U|>0$. These vertices have $b_i=0$. Call a vertex clean when $b_i=0$, so its entire row and column of $D$ vanish.

Two clean vertices of different deviations are impossible. Indeed, take the entry $i,j$ of the commutator of $M$ with $M^2$, with $x_i=0,x_j=1$. The displayed formula for $M^2$ gives $3S_{ij}=1$. Thus every vertex outside $U$ has $b_i>0$, forcing $c_i=0$. Each such vertex is blue to every vertex in $U$. For $j\in U$ the equation $b_j=0$ gives $(Sx)_j=0$, so $j$ has $(h-1)/2$ red neighbours in $U$. Its degree is $k$, whence $h=2k+1=N$.

The red graph is therefore regular of degree $k$, with $s-5$ common neighbours on edges and $s$ on nonedges. On $\mathbf1^\perp$ its eigenvalues are $(-5\pm\sqrt{4s+9})/2$, by the common-neighbour identity. The difference of the two multiplicities times $\sqrt{4s+9}$ is $16s-32$, by the zero trace. Thus $w=\sqrt{4s+9}$ is rational, hence integral. Since $w$ is odd and $w\mid 4(w^2-17)$, it divides 17. This forces $w=17$ and $s=70$. The converse follows by substituting the stated parameters into the two page counts.

## Negative deviations

Now put $z=-x$, let $U$ be the support of $z$, and write $h=|U|>0$. The vanishing identity forces $c_i=0$ on $U$, so $U$ is a red clique and $b_i=h-1$ there. Every vertex outside $U$ with positive $b_i$ also has $c_i=0$. Let $T$ be this set and $t=|T|$. These vertices are red to all of $U$ and have $b_i=h+1$. The other vertices form the clean set $C$. Write $d=h+1$ and let $y$ denote the indicator of $T$. Summing the deficits gives
$$
N=h(h+4)+dt,\qquad N+4=(d+1)^2+dt.
$$
We have
$$
M\mathbf1=4z,\quad Mz=\mathbf1-hz-dy,\quad My=-tz+hy.
$$
For the second equality, $Mz$ takes the values $1-h,-h,1$ on $U,T,C$, respectively. For the last, compute $M^2z$ in two ways using $Dz=(h-1)z$.

### A nonempty set $T$ is impossible

Suppose $t>0$. Let $F=M_{TT}$, $E=D_{TT}$, $P=M_{CT}$. The matrix $E$ is symmetric, has nonnegative integer entries, zero diagonal and constant row sum $d$. The matrix $F$ has diagonal $-2$, off-diagonal entries $\pm1$ and row sums $h$. Commuting $M$ with $M^2$ in the $C,T$ block gives $PE=0$. Indeed the $J$ commutator vanishes there, and $D$ is supported on the two square blocks indexed by $U,T$. In the $T,T$ block of $M^2$ we get
$$
F^2+P^\top P=(N+4)I-dJ-4E.
$$
Let $Q$ be orthogonal projection onto the column space of $E$, of rank $r$. Then $PQ=0$, $EQ=E$, $JQ=J$. In particular
$$
(N+4)r-dt=\operatorname{tr}(F^2Q)\le\operatorname{tr}(F^2)=t(t+3).
$$
Each column of $E$ has at most $d$ nonzeros. The supports of any basis of columns must cover the $t$ rows, so $t\le dr$. Combining the two inequalities yields
$$
0\le dr-t\le\frac{(d-1)t}{N+4}<1.
$$
Consequently $t=dr$. The supports of the chosen basis columns give a partition into $r$ classes of size $d$. Each basis column is the indicator of its class and every column is constant on each class. The nonnegative integer entries and the column sums imply that **every** column is one of the class indicators. By symmetry the matrix is constant on pairs of classes. At the class level it is a permutation matrix of a fixed-point-free involution because its diagonal vanishes. In particular $r$ is even.

The projection $Q$ averages within each class. For the Frobenius norm we have
$$
\|F(I-Q)\|_F^2=t(t+3)-(N+4)r+dt=t-r.
$$
Since the diagonal of $F$ is $-2$ and every other entry is at least $-1$, averaging over the classes gives $\operatorname{tr}(FQ)\ge -t-r$. Hence
$$
\|(F+I)(I-Q)\|_F^2
=(t-r)+2\operatorname{tr}(F(I-Q))+(t-r)\le0.
$$
Thus $F+I=(F+I)Q$. Each row consists of $r$ constant blocks of $d$ signs. Its sum is $h+1=d$, so the $r$ signs sum to one. This contradicts the evenness of $r$.

### The case $T=\varnothing$

Here $N+4=(h+2)^2$. Write $W=D+\operatorname{diag}(z)-zz^\top$. It has zero diagonal, is supported on $U\times U$, and has zero row sums. We have
$$
M^2=(N+4)I-J-4zz^\top-4W.
$$
Since $M\mathbf1=4z$ and $Mz=\mathbf1-hz$, the matrix $M$ commutes with $J+4zz^\top$, hence also with $W$. By support and $M_{UU}=I-J$, this implies $MW=W$. Multiplication by $W$ in the last display gives $4W^2=(N+3)W$. Taking traces forces the real symmetric matrix $W$ to vanish.

On the span of $\mathbf1,z$ the trace of $M$ is $-h$. On its orthogonal complement, $M^2=(h+2)^2I$. Thus the trace on that complement must be an integer multiple of $h+2$. But it equals
$$
-2(N-h)+h=-2h^2-5h=-(h+2)(2h+1)+2.
$$
As $h+2>2$, this is impossible. $\square$
