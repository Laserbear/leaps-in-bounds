# Why 31 vertices suffice for two pages against fourteen

Consider a two-coloring on 31 vertices with no red $B_2$ and no blue $B_{14}$. Each red edge has at most one common red neighbor. Each blue edge has at most thirteen common blue neighbors. We derive a contradiction by counting induced subgraphs on eight vertices in this hypothetical coloring.

The [complete bipartite construction](lean/BookExtension/Lower.lean) on 30 vertices proves the matching lower bound. Color across the two parts of size 15 in red and within the parts in blue. A red edge then has no common red neighbors and a blue edge has thirteen common blue neighbors.

## Counting labeled embeddings

For a red graph $H$ let $F(H)$ count the [injective maps](lean/BookExtension/Embeddings.lean) into the coloring that preserve both colors. All missing edges of $H$ are blue. Isomorphic graphs have the same count, since relabeling the domain gives a bijection. We keep the labels when enumerating extensions. There is no division by the order of an automorphism group.

Here is the size of the [table of representatives](lean/BookExtension/Atlas2L7.lean) at each order.

| Vertices | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Representatives | 1 | 1 | 2 | 4 | 9 | 22 | 69 | 255 | 1,301 |

Starting from each representative on $t<8$ vertices, there are $2^t$ ways to color the edges to a new vertex. Across all levels this gives 37,947 extensions to check. For each one, the [Lean verification](lean/BookExtension/Atlas.lean) checks either a red edge with too many common red neighbors or a permutation to the next representative. The blue restriction cannot fail on just eight vertices. Starting with the empty graph and extending eight times proves that at least one final count is positive. The argument only needs coverage of possible graphs.

## Nonnegative quantities at a fixed root

Fix an embedding of an ordered graph on $t$ vertices, called the root. The remaining set $U$ has $D=31-t$ elements. For an edge $e$ of the root let $u_e$ be its page limit minus its pages inside the root. Let $I_e(x)$ indicate that $x\in U$ adds a page of the edge's color. Then

$$
S_e=u_e-\sum_{x\in U} I_e(x) \ge 0.
$$

Choose an integer weight $w(x)$ using only the colors from $x$ to the root. A symmetric integer weight $v(x,y)$ may also use the color of $xy$. Write

$$
L=\sum_{x\in U}w(x),\qquad
P=\sum_{x,y\in U,\ x\ne y}v(x,y).
$$

The certificate uses 1,162 nonnegative expressions with positive integer multipliers. We sum each expression over all embeddings of its specified root. The weights may have either sign.

| Root size | Expression | Number used | Lean derivation |
|---:|---|---:|---|
| 7 | $S_e$ | 207 | [Page limits](lean/BookExtension/FlagSums.lean) |
| 6 | $S_eS_f$ | 188 | [Products](lean/BookExtension/Triples.lean) |
| 6 | $L^2$ | 150 | [Squares](lean/BookExtension/FlagSums.lean) |
| 5 | $S_eL^2$ | 499 | [Weighted squares](lean/BookExtension/Extra.lean) |
| 4 | $P^2$ | 118 | [Pairs](lean/BookExtension/PairMass.lean) |

Each row expands into a sum over exactly $8-t$ distinct new vertices. To see why, consider the simplest row. Summing $u_e-DI_e(x)$ over $x$ gives $DS_e$. For the one-vertex weights the identity is

$$
\sum_{x\ne y}w(x)\left(w(x)+(D-1)w(y)\right)=(D-1)L^2.
$$

For the pair weights, expand $P^2$ according to whether the two ordered pairs use two, three or four distinct vertices. Write $v_{ij}=v(i,j)$. Summing over ordered, pairwise distinct $i,j,k,l\in U$ gives

$$
\sum_{i,j,k,l\ \mathrm{distinct}}
v_{ij}\left(2v_{ij}+2(D-2)(v_{ik}+v_{jk})+(D-2)(D-3)v_{kl}\right)
=(D-2)(D-3)P^2.
$$

The factor 2 in the first term accounts for the two orders of the same pair. In the middle term either endpoint can be shared, and the second pair has two orders. The factors involving $D$ come from the choices of unused vertices. These identities preserve nonnegativity. They also put every term on eight vertices, so their coefficients can be added.

## The contradiction

After relabeling extensions and collecting equal terms, the weighted sum has the form

$$
0\le\sum_{j=1}^{1301}c_j F(H_j).
$$

An integer expansion gives $\max_j c_j=-1\,549\,708\,072$. Strict negativity alone suffices. Since every count is nonnegative and at least one is positive, the sum is strictly negative. This excludes the assumed coloring.

The [Lean proof](lean/BookExtension/Moment2S14N31.lean) checks the sign condition with the opposite sign convention. It represents the negative of the sum and subtracts one copy of each count. It then checks that all remaining coefficients are nonnegative. This implies $-c_j\ge1$ for each $j$ without needing the numerical maximum.

To do this efficiently, the [arithmetic check](lean/BookExtension/Packets.lean) stores the signed coefficients at successive powers of $2^{96}$. It separately bounds the total absolute contribution by a number strictly less than $2^{95}$. The [digit lemma](lean/BookExtension/Digits.lean) proves that, under this bound, testing the high bit of every digit and the sign of the whole integer suffices. The [interval lemmas](lean/BookExtension/Intervals.lean) combine consecutive partial sums using their endpoints. All the subtotal equalities are checked by the Lean kernel.

[Back to the results](README.md)
