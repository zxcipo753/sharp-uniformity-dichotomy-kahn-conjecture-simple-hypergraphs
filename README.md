# Sharp uniformity dichotomy for Kahn's conjecture on simple hypergraphs

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**

December 13, 2026 · [Manuscript source](main.tex) · [Repository](https://github.com/zxcipo753/sharp-uniformity-dichotomy-kahn-conjecture-simple-hypergraphs) · [MIT license](LICENSE)

[Kahn's Conjecture 1.2](https://sites.math.rutgers.edu/~jkahn/LMULTI.pdf#page=4) asks whether the list, ordinary and fractional chromatic indices are asymptotically equal at fixed uniformity. For simple hypergraphs this holds through uniformity three and fails at every higher uniformity, even for regular systems.

Here simple means that supports are distinct. Write $D$ for the maximum degree, $F=\chi'_f(H)$ for the fractional chromatic index and $C_r$ for the largest number of edges containing a fixed set of $r$ vertices.

## Simple triples

**Theorem 1** applies to every nonempty simple triple system. Put $s=D^{1/72}$. Visit vertex pairs once in any order. Whenever at least $Ds^{-26}$ unassigned triples contain the current pair, assign that pair to all of them. Let $J$ have one edge per assigned occurrence and set $T=\max\{D,\chi'_f(J)\}$. Then

$$
T\le F\le\chi'(H)\le\chi'_\ell(H)
\le\left\lceil T+2^{1026}D^{71/72}\right\rceil .
$$

For $s\ge2^{1024}$ the coefficient can be reduced to $800$. This gives an error of $O(D^{71/72})$ above $F$ for arbitrary lists, with no restriction on the number of vertices or on $C_2$, even when $C_2=D$.

Sections 7–11 combine local mixtures of graph matchings, delayed updates for singleton blocks and a matching process that normalizes weights at each surviving job.

## Uniformities four and higher

**Theorem 2** gives explicit simple $D$-regular examples for all integers $k\ge4$ and $D\ge3$. With $q=\lfloor D/3\rfloor$, the full construction satisfies

$$
C_1=C_2=C_3=F=D,\qquad C_4=\cdots=C_k=1,
$$

$$
D+\lceil q/5981\rceil\le\chi'(H)\le D+q.
$$

In particular $\chi'_\ell(H)\ge\chi'(H)\ge F+D/17945$, with denominator $17943$ when $3$ divides $D$. For $q=1,2$ the full example has $\chi'=D+1$.

- The full construction uses five permutations and shifted Petersen graphs. Selecting the permutations can be expensive, but the construction requires no coloring search.
- To prescribe $\chi'=D+j$ for any integer $1\le j\le\lceil q/5981\rceil$, Section 6 selects a prefix of the light edges using a finite, potentially exponential-time chromatic-polynomial test. The same degree and codegree profile is retained.
- Padding each labeled job privately preserves the matching polytope and all three indices. The transversal construction in Section 5 gives regularity while preserving simplicity, maximum codegrees, $F$ and $\chi'$. No claim of list-index or matching-polytope preservation is made for this step.

## Boundary cases

**Theorem 3** gives exact ordinary and fractional formulas for joining every edge of a simple graph to every vertex of a common pool. If each triple meets a fixed set of $b$ points in at least two points, the ordinary index is at most $F+O(b^3)$. For arbitrary multiplicities on $p$ fixed supports the bound is $F+p$.

Three books with private third vertices on a triangle have $F=\chi'=\chi'_\ell=3D/2$. A simple triple construction from the Petersen graph has $F=D$ and $\chi'=D+1$ at every $D\ge3$. Whether the worst ordinary excess over $F$ for simple triples is bounded remains open.

## Relation to earlier papers

The qualitative split follows from the [earlier list bound](https://doi.org/10.5281/zenodo.25127214) and the [multihypergraph construction](https://doi.org/10.5281/zenodo.25130549) by padding each labeled job separately. The [triple-codegree phase transition](https://doi.org/10.5281/zenodo.25133217) characterizes sublinear excess in uniformity four. The present paper improves the triple error exponent from $510/511$ to $71/72$ and the linear lower bound from $D/247737603$ to $D/17943$ on the common degree range. It also gives regular realizations and prescribed ordinary indices.

## Finite verification

Run the [companion program](verify_simple_kahn_dichotomy.py) from the repository root with Python 3.8 or later. It uses the standard library and exact arithmetic.

```sh
python3 -W error -I -B verify_simple_kahn_dichotomy.py
```

A successful run ends with `PASS`. Section 13 describes the scope of the checks.

| Check | Result |
| --- | --- |
| Functions on subsets for $q=1,2,3$ | 276 |
| Earlier example at $D=6$ | 9,572 supports, 40,920 jobs, 20,240 designated vertices |
| Short trees at $D=3,\ldots,8$ | 348, 464, 580, 2,784, 3,248, 3,712 jobs respectively, private extensions at $k=4,5,7$ |
| Split coloring at $D=9$ | 16,704 jobs, 1,108 root errors, 2,146 directed leaf errors |
| First light prefixes failing $D$-colorability at $D=3,4,5$ | 14, 19, 24 light jobs |
| Regular systems at $D=3$, full and selected | 10,590 and 10,560 jobs at $k=4$, 22,134 and 22,071 at $k=5$ |
| Shifted copies at $q=1,\ldots,5$ | 1, 8, 48, 256, 1,280 |
| Five-point systems and integer cutoffs | 3,680 cases on 1,023 nonempty systems |
| Matching rows enumerated for the vertex-test dual certificates | 225 |
| Mixing outcomes, designation cases, marking outcomes, small-$\theta$ survival subsets | 3,492, 192, 768, 12,384 |
| Named negative controls | 94 |

The large finite certificates check half-weight matching covers, tight stars and explicit ordinary colorings. A coloring witness gives an upper bound. The general lower bounds, probabilistic estimates and infinite-family results are proved analytically in the manuscript.

[CITATION.cff](CITATION.cff) contains the preferred citation and [.zenodo.json](.zenodo.json) contains the preprint metadata.
