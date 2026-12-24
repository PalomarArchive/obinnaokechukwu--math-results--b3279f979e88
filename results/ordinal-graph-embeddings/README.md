# Embeddings and edge colourings of ordinal product graphs

## Abstract

Let $T_r(\alpha)$ be the incomparability graph of the product of $r$ copies of an ordinal $\alpha$. For infinite $\alpha$, we show that $T_r(\alpha)$ admits a homomorphism to some $T_s(\beta)$ exactly when $s\ge r$, answering a question of Erdős and Hajnal. For graphs represented by well-orders with prescribed cuts, we reduce edge-colouring forcing to a finite test on the cuts. For $r\ge2$ and $q\ge1$, the least dimension of a host forcing a monochromatic copy of $T_r(\omega)$ in $q$ colours is $1+\operatorname{FU}(r-1,q)$, where $\operatorname{FU}$ is the finite unions number; for $r=3$ and $q=2$ it is six. The union of the classes $\mathcal{T}_r$ has the Galvin–Ramsey property for finite but not countably infinite palettes. Requiring repeated comparisons gives integral covering numbers, while fractional covering numbers give the exponential growth rate for products of cut sides.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.05042v1)

## Original problem sources

- P. Erdős and A. Hajnal, [Problems and results in finite and infinite combinatorial analysis](https://www.renyi.hu/~p_erdos/1970-16.pdf#page=7), *Annals of the New York Academy of Sciences* 175 (1970), 115–124, especially p. 121: whether graphs embeddable in an ordinal product graph of arbitrary finite dimension embed into a two-coordinate ordinal product graph. The fixed-dimension and unrestricted Galvin–Ramsey questions are discussed on pp. 118 and 121–122.
- P. Erdős and A. Hajnal, [On decomposition of graphs](https://doi.org/10.1007/BF02280296), *Acta Mathematica Academiae Scientiarum Hungaricae* 18 (1967), 359–377, especially p. 371, the two-coordinate construction.
- P. Erdős and R. Rado, [A partition calculus in set theory](https://doi.org/10.1090/S0002-9904-1956-10036-0), *Bulletin of the American Mathematical Society* 62 (1956), 427–489, Theorem 39 and its corollary. The required equal-target partition theorem is proved in this package.

## Palomar status

The corrected release candidate passed stock Lean and the stock sandboxed Comparator for all 74 advertised targets: 56 principal statements (including all seven original targets) and 18 explicitly named supporting proof-field declarations. The complete named audit and exact source/configuration recheck also passed. Earlier hosted mechanical verification passed, but the Registry renderer could not render seven automatically generated proof-field declarations. The corrected source replaces these declarations and the remaining advertised generated proof-field name with explicit theorems of the same propositions, and uses the same named witnesses in the related statements. Corrected hosted verification and Registry registration remain pending; no Registry entry is claimed.

The proved library covers the dimension hierarchy (`ordinalProductHom_exists_iff_positive`), arbitrary-colour cut criterion (`cutForcingCriterion`), the full equal-target partition theorem (`erdosRado`), positive-dimensional graph-host thresholds (`ordinalClassHost_threshold_allPositive`), the Galvin–Ramsey and palette results, the integral and attained fractional covering optima, and the tensor growth bounds and limits (`TensorCovering.tensor_rate_bounds`, `TensorCovering.tensor_two_limits`). The exact advertised names and permitted standard axioms are listed in [comparator.json](comparator.json). The repeated-comparison full-product formula concerns the edge-bearing case `r ≥ 2`; positive-dimension results cover the one-coordinate case separately.

## Local verification

The corrected release candidate passed 4,789 warning-strict build jobs with pinned Lean 4.37.1 / Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and checked all 482 named declarations using only standard Lean axioms (or none). The stock sandboxed Comparator accepted all 74 targets with all seven reported verification stages and Lean default kernel replay successful. The correction adds eight explicitly named proof-field theorems to the proved library and Challenge surface, and replaces the eight corresponding generated names one-for-one in the Comparator configuration. All mathematical statements and proof coverage are preserved. The named audit retains the original 474 declarations and audits all eight new names. The freshly built Challenge source map contains all 74 advertised declarations, and the eight new declarations have explicit source locations in both Challenge and solution. This local source-map check is not a hosted renderer check. Lake and dependency pins are unchanged. This README and formalization metadata record the fresh local verification; no proof or Comparator input was changed after that verification.

The following local checks passed on 2026-12-24 UTC:

```sh
lake --no-cache --wfail build OrdinalGraphEmbeddings Solution
lake env lean -DwarningAsError=true Audit.lean
lake comparator --json
```

The standalone Challenge intentionally contains statement holes; Solution imports the proved library, not Challenge.
