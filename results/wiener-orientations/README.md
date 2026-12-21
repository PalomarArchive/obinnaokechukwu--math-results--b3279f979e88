# Every orientation can be forced at the minimum Wiener index

## Abstract

The Wiener index of an orientation is the sum of directed distances over ordered pairs, with unreachable pairs contributing zero. Let $F$ be any orientation of a graph $H$ with at least one edge, and let $b,k$ be positive integers. We construct a $k$-connected graph of diameter two and chromatic number $\chi(H)+1$ containing an induced copy of $H$. Exactly two orientations minimize the Wiener index. They are reversals of one another; one restricts to $F$ and preserves all its directed distances. Every other orientation exceeds the minimum by at least $b$. A directed even cycle thus disproves the conjecture of Knor, Škrekovski and Tepeh that every graph has an acyclic minimizer, even for three-colorable graphs. We also express the minimum for odd subdivisions in terms of the maximum cut of the original graph. The decision problem for the minimum is NP-complete even on three-colorable graphs of arbitrarily large girth.

**Lean:** [Code](https://github.com/obinnaokechukwu/math-results/tree/main/results/wiener-orientations), [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000125&version=1) · **Paper:** [Hexagon](https://hexagonmath.org/2612.03268v1)

## Original problem sources

- M. Knor, R. Škrekovski and A. Tepeh, [Some remarks on Wiener index of oriented graphs](https://doi.org/10.1016/j.amc.2015.10.033), *Applied Mathematics and Computation* 273 (2016), 631–636, Conjecture 11. See also Conjecture 4.3 of [the authors’ survey](https://doi.org/10.26493/1855-3974.3077.63a).
- M. R. Garey, D. S. Johnson and L. Stockmeyer, [Some simplified NP-complete graph problems](https://doi.org/10.1016/0304-3975(76)90059-1), *Theoretical Computer Science* 1(3) (1976), 237–267, Theorems 1.1–1.2, for the simple unweighted Max Cut input.
- S. L. Hakimi, E. F. Schmeichel and N. E. Young, [Orienting graphs to optimize reachability](https://arxiv.org/abs/cs/0205042), Theorem 3.1 and the argument for Theorem 3.3, for the historical reachable-pair comparison, not directed-distance minimization.

## Palomar status

Verified locally. Registered in Palomar as `PALOMAR-2026-12-21-000125`, version 1, at source commit `47b976515d9490cda3f1448e77754bfba21077d6`. The eight Comparator targets cover the forcing and cyclic-gap results, the explicit 18,496-vertex example, arbitrary odd subdivisions, the graph-level cut reduction, and the exact certificate characterization and fixed-girth test-count bound. The check count does not give a polynomial-time search for certificates.

The original decision-completeness declarations use the manuscript’s normalized-input word model, conditional on the named `Word.Hard Word.cutProblem` hypothesis. The historical reachability implications likewise retain their cited inputs as hypotheses, not as separately checked results. Neither is a dependency of the main forcing theorem.

## Local verification

Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. All 30 mathematical modules and both Solution roots built, and the separate Challenge compiled. Local Comparator verified all eight statements with Lean, NanoDa, and con-ron. The eight proofs use only `propext`, `Classical.choice`, and `Quot.sound`.
