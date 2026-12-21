# Improved zero-error bounds for the binary adder channel

## Abstract

Several senders transmit binary words and the receiver observes their
coordinatewise integer sum. For the zero-error sum capacity $C_0(t)$
of this channel with $t$ senders, we prove
$1.32043<C_0(2)<1.46015$ in Lindström's unique-sum problem,
improving the published bounds $1.31863$ and $1.48007$.
The exact value remains open. We couple two words by reading one
forwards and the other backwards. At each coordinate the two histories
are independent, so we can favour disagreements locally without changing
either word's law. A sharp inequality for pairs of bits gives the upper
bound. Coupling two partial sums gives an explicit strict gap from
ordinary sum capacity for every $t\ge2$. For the lower bounds we
enlarge short codes by binary switches. An incidence matrix separates
the switch patterns of one sender while a large fibre of the same
matrix supplies words for another. The resulting rates improve on
published constructions for $2\le t\le8$.

**Lean:** [Code](https://github.com/obinnaokechukwu/math-results/tree/main/results/binary-adder-zero-error-bounds), [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000121&version=1) · **Paper:** [Hexagon](https://hexagonmath.org/2612.03442v1)

## Original problem sources

Bernt Lindström, [“Determination of two vectors from the sum”](https://doi.org/10.1016/S0021-9800(69)80038-4), *Journal of Combinatorial Theory* **6**(4) (1969), 402–407. The original two-book problem asks for binary-vector books whose coordinatewise integer sums distinguish all ordered pairs of codewords.

## Palomar status

Verified locally. All 114 proof modules compiled, and Comparator matched all five statements. Lean, NanoDa, and con-ron accepted the Solution; the axiom audit found only the three standard axioms listed below. Registered in Palomar as `PALOMAR-2026-12-21-000121`, version 1, at source commit `47b976515d9490cda3f1448e77754bfba21077d6`.

The five comparison targets concern the actual zero-error sum capacity $C_0(t)$ of independent binary codebooks with distinct integer sums. Rates are in bits per channel use.

| Manuscript | Lean declaration | Claim |
| --- | --- | --- |
| Theorem 1 | `AdderBounds.two_sender_converse` | $C_0(2)<1.46015$. |
| Theorem 2, equation (8) | `AdderBounds.all_sender_converse` | For every $t\ge2$, $C_0(t)\le \operatorname{upper}(t)<h(t)$, with the explicit bound printed in equation (8) and $h(t)$ the fair-sum entropy. |
| Theorem 3, Table 1 | `AdderBounds.table_one` | The strict achievable lower bounds for $t=2,3,4,5,6,7,8$ are, respectively, $1.3204356$, $1.5438587$, $1.7514200$, $1.9057883$, $2.0104726$, $2.0832866$, and $2.1684421$. These are the last-column bounds, including finite losses, not the nominal Table 3 rates. |
| Appendix A | `AdderBounds.appendix_upper` | $C_0(2)\le 1.4601495-0.013\cdot0.00164/1.16$, for the actual unrestricted two-sender capacity. |
| Appendix A | `AdderBounds.residual_converse` | $C_0(2)<1.460132$, also for the actual unrestricted capacity. |

The project does not determine the exact capacity. The scalar-relaxation bracket and the separate residual-separation result are not among the five comparison targets.

## Local verification

The project pins Lean `4.35.0` and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The local run compiled the
proof modules in dependency order, exported the Challenge and Solution
separately, and checked those exact exports with Comparator and three kernels.
All five Solution declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The five placeholders in Challenge are statement templates,
not part of the Solution.

To reproduce the standard check from this project directory:

```sh
lake build
lake comparator --config comparator.json
```
