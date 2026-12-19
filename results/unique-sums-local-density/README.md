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

The full Lean port passed locally on Lean 4.35.0. The three headline theorems
and the real-cutoff transfer passed Comparator with Lean's kernel, NanoDa,
and con-ron. The four corollaries are included in the Lean library but are
not advertised as separate Comparator results. Not registered with Palomar.

## Local verification

Run these from this directory with the pinned Lean toolchain and Mathlib:

```sh
lake build
lake comparator --config comparator.json
```

The local replay checked all 49 proof modules, the Challenge, and the Solution.
The statement comparison used separate exports of the exact checked modules,
then checked the Solution with the three kernels. All four advertised
declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

After the owner makes the repository public, submit the full commit SHA and
`results/unique-sums-local-density/comparator.json`. See
[Palomar's submission guide](https://palomar-registry.org/how-to-submit).
