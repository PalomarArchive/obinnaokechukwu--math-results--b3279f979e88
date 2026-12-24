# Embeddings and edge colourings of ordinal product graphs

## Abstract

Let $T_r(\alpha)$ be the incomparability graph of the product of $r$ copies of an ordinal $\alpha$. For infinite $\alpha$, we show that $T_r(\alpha)$ admits a homomorphism to some $T_s(\beta)$ exactly when $s\ge r$, answering a question of Erdős and Hajnal. For graphs represented by well-orders with prescribed cuts, we reduce edge-colouring forcing to a finite test on the cuts. For $r\ge2$ and $q\ge1$, the least dimension of a host forcing a monochromatic copy of $T_r(\omega)$ in $q$ colours is $1+\operatorname{FU}(r-1,q)$, where $\operatorname{FU}$ is the finite unions number; for $r=3$ and $q=2$ it is six. The union of the classes $\mathcal{T}_r$ has the Galvin–Ramsey property for finite but not countably infinite palettes. Requiring repeated comparisons gives integral covering numbers, while fractional covering numbers give the exponential growth rate for products of cut sides.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.05042v1)

## Original problem sources

- P. Erdős and A. Hajnal, [Problems and results in finite and infinite combinatorial analysis](https://www.renyi.hu/~p_erdos/1970-16.pdf#page=7), *Annals of the New York Academy of Sciences* 175 (1970), 115–124, especially p. 121: whether graphs embeddable in an ordinal product graph of arbitrary finite dimension embed into a two-coordinate ordinal product graph. The fixed-dimension and unrestricted Galvin–Ramsey questions are discussed on pp. 118 and 121–122.
- P. Erdős and A. Hajnal, [On decomposition of graphs](https://doi.org/10.1007/BF02280296), *Acta Mathematica Academiae Scientiarum Hungaricae* 18 (1967), 359–377, especially p. 371, the two-coordinate construction.
- P. Erdős and R. Rado, [A partition calculus in set theory](https://doi.org/10.1090/S0002-9904-1956-10036-0), *Bulletin of the American Mathematical Society* 62 (1956), 427–489, Theorem 39 and its corollary (pp. 467–470). The Lean auxiliary theorem `erdosRado` formalizes the required equal-target partition result, adapting the authors’ transfinite greedy branch and terminating colour-table construction to total finite-set colourings with the arity restricted in the induction. It is attributed to Erdős and Rado, not presented as a new partition theorem.

## Palomar status

The corrected proof snapshot (`8625f7cc2587432bb590820a3997bcd18d992881`) passed stock Lean and the stock sandboxed Comparator for all 74 advertised targets: 56 principal statements (including all seven original targets) and 18 explicitly named supporting proof-field declarations. Its hosted mechanical verification and Challenge renderability check also passed. The subsequent review requested a more precise mathematical narrative and metadata. This revision addresses those requests without changing any Lean source, Lake input, or Comparator target. Review and Registry registration of this revised snapshot remain pending; no Registry entry is claimed.

The proved library covers the dimension hierarchy (`ordinalProductHom_exists_iff_positive`), arbitrary-colour cut criterion (`cutForcingCriterion`), the full equal-target partition theorem (`erdosRado`), positive-dimensional graph-host thresholds (`ordinalClassHost_threshold_allPositive`), the Galvin–Ramsey and palette results, the integral and attained fractional covering optima, and the tensor growth bounds and limits (`TensorCovering.tensor_rate_bounds`, `TensorCovering.tensor_two_limits`). The exact advertised names and permitted standard axioms are listed in [comparator.json](comparator.json). The repeated-comparison full-product formula concerns the edge-bearing case `r ≥ 2`; positive-dimension results cover the one-coordinate case separately.

### Cut forcing and palette optima

Write $[r]=\{0,\ldots,r-1\}$. A coordinate cut consists of an unordered pair of complementary, nonempty sides; a graph in the cut class of $A$ has $r$ well-orders such that each edge's comparison cut belongs to the finite family $A$. For nonempty cut families $A$ on $[r]$ and $B$ on $[s]$, a nonempty palette $Q$, and $d>0$, `cutForcingCriterion` characterizes forcing as follows. For each colouring $c:B\to Q$ of the target cuts, one may choose a coordinate map $\phi:[s]\to[r]$ (not required to be injective). The map is admissible if for every $D=\{P,P^c\}\in A$, the pullback $\{\phi^{-1}(P),\phi^{-1}(P^c)\}$ is a cut in $B$. All pulled-back cuts must have $c$-colours in one palette of at most $d$ colours. This condition is equivalent to the statement that for every graph $G$ in the cut class of $A$, there is a host graph in the cut class of $B$, fixed before its edges are coloured, in which every $Q$-edge-colouring contains a copy of $G$ using at most $d$ colours. The copies are injective edge-preserving maps (weak embeddings); they need not preserve nonedges. The criterion is also equivalent to forcing the canonical separated $A$-cut graph.

For same-class forcing, let $m(A)$ be the minimum number of distinct cuts in the pullback image of $A$ under an admissible map $[r]\to[r]$; the identity is admissible, so this minimum exists. For a finite nonempty palette of size $q$, the exact least number of colours guaranteed is $\min(q,m(A))$; for an infinite palette it is $m(A)$ (`selfCutClassForces_finitePalette`, `selfCutClassForces_infinitePalette`). In particular, monochromatic same-class forcing in two colours holds exactly when two coordinates are separated by every cut of $A$.

### Host dimension threshold

Let $r=k+1\ge2$ and $q\ge1$. The finite unions number $\operatorname{FU}(k,q)$ is the least ground-set size for which every $q$-colouring of its nonempty subsets has $k$ pairwise disjoint nonempty blocks whose nonempty unions all have the same colour. For $s=n+1\ge2$, the selected whole-class theorem `ordinalClassHost_threshold` says that **every** graph $G$ in the full $r$-cut class (equivalently, weakly embeddable into an $r$-coordinate ordinal product graph) has a forcing host at dimension $s$ exactly when

$$s\ge 1+\operatorname{FU}(r-1,q).$$

The quantifiers are: for every such $G$ there exist a host $H_G$ and an ordinal $\beta_G$ with an injective edge-preserving map from $H_G$ into $T_s(\beta_G)$, and for every $q$-colouring of the edges of this host there is a monochromatic weak copy of $G$. The host may depend on $G$, but is chosen before the colouring. The selected whole-class statement assumes $s\ge2$. The additional proved theorem `ordinalClassHost_threshold_allPositive` extends the same whole-class equivalence to every positive host dimension, including $s=1$. The selected single-guest theorem `ordinalOmegaHost_threshold` gives the same exact threshold for $T_r(\omega)$ for all $s\ge1$. For $r=3,q=2$, $\operatorname{FU}(2,2)=5$, so the least host dimension is six.

### Repeated comparisons and covering dimensions

For $b\in\mathbb N$, the repeated-comparison dimension $D_b(G)$ is the least number of well-orders on the vertex set (repetition allowed) such that along every edge $xy$ at least $b$ of the indexed orders have the strict comparison $x<y$ and at least $b$ have $y<x$. It is infinite if no finite such family exists. For a finite family $\mathcal H$ of nonempty subsets of a finite coordinate set $I$, define the integral covering number $\tau_b(\mathcal H)$ as the minimum of $\sum_{i\in I}m_i$ over nonnegative integer weights with $\sum_{i\in S}m_i\ge b$ for every $S\in\mathcal H$; this minimum is attained. Write $H_A=\operatorname{cutSides}(A)$ for the family of both sides of all cuts of $A$.

For $r\ge1$ and nonempty $A$, `repeated_cut_maximum_with_edge` gives the sharp upper bound $D_b(G)\le\tau_b(H_A)$ for each graph $G$ with an edge in the cut class of $A$. Equality is attained by the separated cut graph $S_A$ on increasing natural-number tuples, which belongs to the class and has an edge. For the full ordinal product, `ordinalProduct_D_b` gives $D_b(T_r(\alpha))=br$ for $r\ge2$, $\alpha\ge\omega$, and natural $b$. For a nonempty family $\mathcal H$ of nonempty subsets of $[n]$ with $n>0$, adjoin a new anchor coordinate, the singleton anchor cut, and the cut given by each lifted member of $\mathcal H$ and its complement. The resulting separated anchored graph $G_{\mathcal H}$ satisfies $D_b(G_{\mathcal H})=b+\tau_b(\mathcal H)$ for every natural $b$ (`anchor_graph_D_b`).

The fractional covering number $\tau^*(\mathcal H)$ is the attained minimum of $\sum_{i\in I}w_i$ over nonnegative real weights with $\sum_{i\in S}w_i\ge1$ for all $S\in\mathcal H$; minimizing weights can be chosen at most one. For $b>0$,

$$\tau^*(\mathcal H)\le\frac{\tau_b(\mathcal H)}{b}\le\tau^*(\mathcal H)+\frac{|I|}{b},$$

so $\tau_b(\mathcal H)/b\to\tau^*(\mathcal H)$. For the anchored graph this gives the bounds shifted by one with error $n/b$, and limit $D_b(G_{\mathcal H})/b\to1+\tau^*(\mathcal H)$ (`tauStar_attained`, `tau_b_ratio_bounds`, `anchor_graph_ratio_bounds`, `anchor_graph_ratio_tendsto`).

### Tensor cuts and the two limits

For nonempty $A$ on $[r]$ with $r\ge1$, and $n>0$, choose any $n$ sides $P_1,\ldots,P_n$ from $H_A$. The rectangular side $R=P_1\times\cdots\times P_n\subseteq[r]^n$ is indexed in $[r^n]$ by the tensor-coordinate bijection and paired with its complement in the whole coordinate set. The tensor cut family $A^{\otimes n}$ consists of these unordered cuts, with duplicates removed; the complement need not itself be a rectangle. Both sides are nonempty.

The measured quantity is the integer dimension $d_n=\tau_1(\operatorname{cutSides}(A^{\otimes n}))$, equal to $D_1$ of the separated tensor-cut graph (`TensorCovering.tensorGraph_D_one`), with $d_0=1$. Put $\rho=\tau^*(H_A)$. The finite-power bounds (`TensorCovering.tensor_rate_bounds`) are, for $n>0$,

$$\rho^n\le d_n\le\left\lceil\rho^n(1+n\log|H_A|)\right\rceil.$$

For this nonempty cut family, the two limits in `TensorCovering.tensor_two_limits` are

$$\lim_{n\to\infty}d_n^{1/n}=\rho,\qquad
\lim_{b\to\infty}\frac{D_b(S_A)}{b}=\rho.$$

The first is an $n$th-root limit of the integer tensor dimensions, not a limit of the tensor cut cardinality or an unnormalised dimension; the second is the repeated-comparison ratio of the original separated cut graph.

## Local verification

The corrected release candidate passed 4,789 warning-strict build jobs with pinned Lean 4.37.1 / Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and checked all 482 named declarations using only standard Lean axioms (or none). The stock sandboxed Comparator accepted all 74 targets with all seven reported verification stages and Lean default kernel replay successful. The correction adds eight explicitly named proof-field theorems to the proved library and Challenge surface, and replaces the eight corresponding generated names one-for-one in the Comparator configuration. All mathematical statements and proof coverage are preserved. The named audit retains the original 474 declarations and audits all eight new names. The freshly built Challenge source map contains all 74 advertised declarations, and the eight new declarations have explicit source locations in both Challenge and solution. This local source-map check is not a hosted renderer check. Lake and dependency pins are unchanged. This README and formalization metadata record the fresh local verification; no proof or Comparator input was changed after that verification.

The following local checks passed on 2026-12-24 UTC:

```sh
lake --no-cache --wfail build OrdinalGraphEmbeddings Solution
lake env lean -DwarningAsError=true Audit.lean
lake comparator --json
```

The standalone Challenge intentionally contains statement holes; Solution imports the proved library, not Challenge.
