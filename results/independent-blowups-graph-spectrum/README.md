# Independent blow-ups and the asymptotic spectrum of graphs

## Abstract

The asymptotic spectrum of graphs consists of the normalized monotone
graph invariants that add under disjoint union and multiply under the
strong product. Zuiddam showed that their pointwise minimum is the
Shannon capacity $\Theta$. We answer a question of Roberson, recorded by Fritz and also
raised by Vrana, by showing that spectral points need not multiply under
the lexicographic product. For nonempty graphs $F,G$, the supremum of
$f(F)f(H)/f(G\circ H)$ over spectral points $f$ and nonempty graphs $H$
is $\kappa(F)/\Theta(G)$, where $\kappa$ is the fractional packing number.
Edgeless inner graphs suffice to approach the supremum. Thus $f(G\circ
H)=f(G)f(H)$ for every $f$ and $H$ precisely when
$\Theta(G)=\kappa(G)$. The pentagon gives a strict inequality and, by
an observation of Fritz, rules out density of his construction from
linear-like semiring families. Randomly selecting one vertex from each
fibre in each coordinate separates graphs whose powers have equal
independence numbers after strong multiplication by any graph.
We determine the cost in noiseless bits of preserving all zero-error
distinctions and prove that every pointwise minimal spectral point
is multiplicative under the lexicographic product.

**Paper:** [Hexagon](https://hexagonmath.org/2612.03806v1)

## Original problem sources

- Roberson’s question in Fritz, [*A unified construction of semiring-homomorphic graph invariants*, Problem 6.10](https://arxiv.org/pdf/1901.01090v3#page=23).
- Vrana, [*Probabilistic refinement of the asymptotic spectrum of graphs*, §4.4](https://arxiv.org/abs/1903.01857).

## Palomar status

The nine submission statements cover the ratio, multiplicativity criterion,
minimal spectral points, the blow-up rate, the pentagon witnesses,
Fritz non-density, sampling, and equality of the independence-count tests.
The separation follows from the strict spectral witnesses together with
the equality of those tests. All 62 proof modules compiled locally.
Comparator accepted all nine statements with the Lean, NanoDa, and
con-ron kernels. The package has not been submitted to Palomar.

## Local verification

From the result directory on the pinned Lean toolchain:

```sh
lake build
lake comparator --config comparator.json
```

Use the full commit SHA and
`results/independent-blowups-graph-spectrum/comparator.json` to submit with
[Palomar](https://submit.palomar-registry.org/).
