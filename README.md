# Book Ramsey numbers

**laserbear · December 2026**

This branch collects explicit colorings and Lean proofs. The book $B_m$ consists of $m$ triangles sharing an edge. Its pages need not be independent. The number $R(B_m,B_s)$ is the smallest order forcing a red $B_m$ or a blue $B_s$ in every two-coloring of the edges of a complete graph.

[Finite results](Bounds.md) records the changes for 67 parameter pairs against a fixed Leaps in Bounds snapshot. Both bounds agree in 15 of those rows. This comparison measures progress against the snapshot. Several proofs specialize earlier theorems or reuse existing graphs.

## Exact values and uniform bounds

* [Three near-diagonal values](lean/BookExtension/ThreeValues.lean) are $R(B_9,B_{12})=43$, $R(B_9,B_{13})=45$ and $R(B_{10},B_{13})=47$. Each result combines a graph on one fewer vertex with an upper bound. The first and third upper bounds [specialize NeoKazuya’s theorem](lean/BookExtension/GapThreeInstances.lean).
* [Books differing by four pages](lean/BookExtension/GapFour.lean) satisfy $R(B_{s-4},B_s)\le4s-7$ for $s\ge5$ and $s\ne70$. At $s=70$, the value is at most 274. It equals 274 precisely when a strongly regular graph with parameters $(273,136,65,70)$ exists. The [mathematical argument](GapFour.md) explains where the exception comes from. The proof leaves that existence question open.
* [Two pages](lean/BookExtension/Diamond.lean) give $R(B_2,B_s)=2s+3$ for all $s\ge14$. The [order-31 counting argument](Methods.md) treats the endpoint. [Wesley, Theorem 3, Table 1](https://arxiv.org/pdf/2410.03625v2#page=3) gives 29 at 13 pages and 28 at 12. Thus the least integer from which the formula holds without exception is **13**. The passage from 14 to 13 uses the published result. The obstruction at 12 also has a [Lean witness](lean/BookExtension/GraphSchlafli.lean).
* [Three pages](three/lean/BookTwentyFamily.lean) give $R(B_3,B_s)=2s+3$ for all $s\ge20$. In particular $R(B_3,B_{20})=43$. The proof at 20 uses a count around a red triangle. The other ranges are $s=21$, $22\le s\le46$ and $s\ge47$.
* [All positive page counts](lean/BookExtension/Ranges.lean) satisfy $R(B_m,B_s)=2s+3$ whenever **at least one** of the following five inequalities holds.

$$
10m\le s,\qquad 9m+8\le s,\qquad 17m+27\le 2s,\qquad
8m+34\le s,\qquad 71m+487\le9s.
$$

The [lower bound](lean/BookExtension/Lower.lean) for all five ranges uses a red complete bipartite graph with two parts of size $s+1$. A red edge lies in no triangle. A blue edge lies within one part and has just $s-1$ common blue neighbors.

## How the proofs work

The [graph checker](lean/BookExtension/GraphCheck.lean) checks the diagonal, symmetry and common-neighbor counts in both colors. Each graph file supplies its own row masks. The [witness index](lean/BookExtension/Witnesses.lean) includes the 46 lower bounds of [PR #588](https://github.com/daniel-munro/leaps-in-bounds/pull/588) and the known 27-vertex example from the lines on a cubic surface.

For some upper bounds it suffices to count [pages and four-cliques](lean/BookExtension/Four.lean) and check a [degree inequality](lean/BookExtension/Spines.lean). For the others we count labeled embeddings of small induced graphs. The [transition tables](lean/BookExtension/Atlas.lean) check each extension by giving either a permutation to a representative or a forbidden book. [Unused pages and squares](lean/BookExtension/FlagSums.lean) have nonnegative total. A suitable sum of these expressions gives strictly negative coefficients on all feasible induced graphs of a fixed order, which is impossible since at least one occurs. Some proofs also use [squares of counts of pairs](lean/BookExtension/PairMass.lean). All coefficients are integers.

The uniform inequalities follow by [tracking quadratic coefficients](lean/BookExtension/Poly.lean) as the book sizes vary. The proof checks the constant coefficient and both higher coefficients for every column. The same linear combination therefore gives the required contradiction over a whole range of sizes.

## Reproduction

Use Lean and Mathlib 4.36.0 as pinned here. These commands start with the three smaller exact examples. The main statements follow the registry's [definitions](lean/LeapsInBounds/Statements/BookRamsey.lean).

~~~sh
lake exe cache get
export LEAN_NUM_THREADS=4
lake build BookExtension.ThreeValues
lake env leanchecker --fresh --verbose BookExtension.ThreeValues
lake build BookExtension.Ranges
lake build BookExtension.Results
~~~

The three-page family has an independent Lake project. From the root of this checkout run

~~~sh
cd three
lake exe cache get
export LEAN_NUM_THREADS=4
lake build BookTwentyFamily
lake env leanchecker --fresh --verbose BookTwentyFamily
~~~

The [standalone theorem statements](lean/BookExtension/Claim2S15.lean) unfold the definition of a book using only Mathlib. Each includes an explicit check by definitional equality. [Check.lean](Check.lean) is the registry checker with the set of proof modules enlarged to include this project. It checks theorem types, replays declarations in the kernel and permits only `propext`, `Classical.choice` and `Quot.sound`. A successful check prints `{}`. For example, from the project root run

~~~sh
lake build BookExtension.Claim2S15
lake env lean --run Check.lean claims/2-15.json
~~~

### The order-31 proof

The [counting argument](Methods.md) for $R(B_2,B_{14})=31$ explains the five kinds of nonnegative expressions and the final check on 1,301 coefficients. This is the largest computation in the collection. Allow several hours and ample memory. Building the smaller examples above does not require it.

~~~sh
export LEAN_NUM_THREADS=4
lake build BookExtension.Diamond BookExtension.Claim2S14
lake env lean -j4 --run Parallel.lean claims/2-14.json
~~~

The [standalone statement](lean/BookExtension/Claim2S14.lean) includes the definitional equality check. The [parallel checker](Parallel.lean) replays the common lemmas, then each of 1,112 independent modules against the same checked environment. It compares the declarations on reimport before checking the final deductions. The last line on standard output must be `{}`. A nonempty object lists failures. To replay the same proof in a single sequence, replace the last command with `lake env lean --run Check.lean claims/2-14.json`.

## Credits

The April 2026 searches by laserbear used no AI assistance. OpenAI Codex carried out the later searches, certificate generation and formalization under laserbear’s direction. The [29 upper-bound proofs in PR #589](https://github.com/daniel-munro/leaps-in-bounds/pull/589) use the registry’s module layout. Five of them use computed subtotals or tables that Lean checks against their definitions. This collection includes the explicit values. The [earlier registry contribution](https://github.com/daniel-munro/leaps-in-bounds/pull/580) gives the construction history for the three-page cases. The graph certificates in [PR #588](https://github.com/daniel-munro/leaps-in-bounds/pull/588) distinguish the searches from unmodified graphs in [Royle and Holt’s census](https://doi.org/10.5281/zenodo.4010122) and extensions of existing graphs, including a construction by Ruslan Varfolomeev (iFrav).

The registry definitions, supporting lemmas and checker come from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/tree/3b7352a1cb1d744586404448e49373862d1bb6f6) under its [MIT license](lean/LeapsInBounds/LICENSE). The arguments use the work of tre1d, HITESH4577 and NeoKazuya. For related degree methods see [Dai and Lin](https://arxiv.org/abs/2606.07214) and [Kalfus and Lidický](https://arxiv.org/abs/2606.05629).
