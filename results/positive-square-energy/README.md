# Positive square energy above the unicyclic threshold

## Abstract

Let $s^+(G)$ be the sum of the squares of the positive adjacency
eigenvalues of a graph $G$. We prove that $s^+(G)>n+1/16$ for every
connected graph on $n$ vertices with at least $n+1$ edges. This proves a stronger version of the bound conjectured by
Akbari, Kumar, Mohar, Pragada and Zhang. The same estimate holds for zero-diagonal
Hermitian matrices on such graphs when the edge moduli are at least one
and every triangle product has nonnegative real part. We allow arbitrary
weighted bipartite graphs at the vertices so that a leaf can be removed
without changing the matrix. Increasing the surviving edge moduli before
rescaling gives an estimate for the sum over all vertex deletions.
For connected graphs, equality $s^+(G)=n$ holds precisely for
bipartite unicyclic graphs. We also obtain sharp bounds on
$\sqrt{s^+(G)}/R(G)$, where $R(G)$ is the Randić index.
For connected graphs with exactly two simple cycles, the infimum
of $s^+(G)-n$ is $5-2\sqrt5$.

**Lean:** [Code](https://github.com/obinnaokechukwu/math-results/tree/main/results/positive-square-energy), [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000127&version=1) · **Paper:** [Hexagon](https://hexagonmath.org/2612.03850v2)

## Original problem sources
- Akbari, Kumar, Mohar, Pragada and Zhang, [Refinement of a conjecture on positive square energy of graphs](https://arxiv.org/abs/2506.07264), Conjecture 1.2 and the equality/triangle questions in Conjectures 9.3–9.4.

## Palomar status

Passed local Comparator. Registered in Palomar as `PALOMAR-2026-12-21-000127`, version 1, at source commit `47b976515d9490cda3f1448e77754bfba21077d6`. The Challenge advertises the strict ordinary, Hermitian and attachment-infimum bounds; ordinary classification; the arbitrary-phase lower bound; the sharp Randić ratio and its order-two exception; triangle-free comparison and equality; the strict and sharp results for exactly two simple cycles; and the full-class interval for the gap infimum. The full-class sharp constant remains open. “Exactly two simple cycles” counts distinct undirected cycle edge sets and is not interchangeable with cycle rank two. The manuscript’s graph census is computational and is not claimed as a Lean theorem.

## Local verification

Lean 4.35.0 and the resolved Mathlib dependency set are pinned. Guarded
sequential stock Lean (`lean -j1 -M 3000`) compiled all 140 modules. The
15 intentional statement holes are confined to `Challenge.lean`, which
the Solution does not import. All 15 Solution declarations passed
`#print axioms` with only `propext`, `Classical.choice`, and `Quot.sound`.

Fresh Challenge and Solution exports from `leanexport` passed
`lake comparator` on Lean's default kernel, nanoda, and con-ron.
No CI was run.
