# Local density of sets with unique sums

Obinna Okechukwu. This directory holds the Lean formalization and its submission configuration.

## Abstract

Let $A$ and $B$ be sets of positive integers for which a sum $a+b$
determines its summands. We construct such a pair with $B=2A$ for which
every interval $(x,(1+c)x]$ contains at least $\eta_c\sqrt x$ elements
of each set, for every fixed $c>0$ and all sufficiently large $x$.
This disproves a 1984 conjecture of Erdős and Freud.
For $r$ sets whose counts in $[x,2x)$ have orders $x^{\alpha_i}$
with $\sum_i\alpha_i=1$, we characterize all simultaneous lower bounds
on dyadic cell counts: the normalized demands at each fixed cell length
must have uniformly bounded sum. This gives the sharp gap order
$x^{1-\alpha_i}\log x$ and permits a sumset of lower density arbitrarily
close to one.
Finally, write $\mathrm{SP}=\limsup A(x)B(x)/x$ and
$\mathrm{IN}=\liminf\min\{A(x),B(x)\}/\sqrt x$. We prove
$\mathrm{IN}\le5(2-\mathrm{SP})^{1/4}$ and show that no larger exponent is possible.
This disproves the conjectural square-root bound in Fang and Sándor's
Problem 1.5.

## Original problem sources

- Erdős and Freud, *On Disjoint Sets of Differences* (1984), [p. 109, equation (26)](https://www.renyi.hu/~p_erdos/1984-10.pdf#page=11).
- Fang and Sándor, *On disjoint sets*, [Problem 1.5](https://arxiv.org/abs/2208.11357).

## Palomar status

The original Lean project proved all three theorems and four corollaries on
Lean 4.34.1. This package is **not yet ready to submit**. The target toolchain is
Lean 4.35.0; port the proof modules and recheck them on the matched Mathlib
release. Do not interpret the toolchain file as proof of a successful port.

The selected project directory will be `results/unique-sums-local-density`.
## Local verification

Palomar-port verification is pending. Before marking the project ready:

1. Pin the Mathlib commit and Lake manifest in this directory; build locally.
2. Put the faithful statement surface in `Challenge.lean` and the corresponding
   proved statements in `Solution.lean`. Keep the Challenge import closure
   within the current Palomar policy.
3. Run the module and axiom checks and local Comparator with
   `comparator.json`. Record exactly which headline declarations passed.
4. Complete `formalization.yaml`, including provenance, automation, fidelity
   and review status. Use the repository-root Apache-2.0 license in the metadata.
5. After the owner makes the repository public, submit this project's
   `comparator.json` with the exact pushed 40-character commit SHA.
   See [Palomar's submission guide](https://palomar-registry.org/how-to-submit).
