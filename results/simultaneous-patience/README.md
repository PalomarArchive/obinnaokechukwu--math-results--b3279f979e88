# Simultaneous patience in matrix games

## Abstract

How small a probability can a matrix game force both players to use? For payoffs in $\{0,\ldots,q\}$, let $P_q(n)$ be the largest patience required of both players for optimal play in an $n\times n$ game. We prove that $P_q(n)^{1/n}/\sqrt n$ tends to $q/2$ for every fixed positive integer $q$. The limit persists under uniqueness and full support. In the lower-bound construction, each payoff entry can be computed in time polynomial in $\log n$ and $\log q$.

More generally, forcing $k$ rare actions on each side changes the effective dimension from $n$ to $n-k$. Using Kolpakov's bound on gaps between Hadamard orders, we determine the logarithm of the extremal cost to within $O(\log^2 n)$, uniformly in $k$ and for polynomially bounded $q$. A different construction gives one game for both players and every rank, with a uniform additive error of $200(C+1)N\log\log N$ in the logarithmic rank costs for $N\ge 2^{128}$ and $1\le q\le N^C$. This error can exceed the main term near full rank (for instance, within about $\sqrt N$ of $N$), and is distinct from the $O(\log^2 N)$ additive error for the separately optimized rank extrema. In fair reachability games with one nonabsorbing state that admit exact optimal stationary play, one determinant bound controls the product of the denominators of a suitable pair of optimal strategies. The corresponding root scale is $\sqrt q\,n^{1/4}$.

**Lean:** [Code](./) · **Paper:** [Hexagon](https://hexagonmath.org/2612.05818v1)

## Original problem sources

- K. A. Hansen, R. Ibsen-Jensen, V. V. Podolskii and E. Tsigaridas, [Patience of matrix games](https://doi.org/10.1016/j.dam.2013.05.008), Discrete Applied Mathematics 161 (2013), 2440–2459. The simultaneous problem concerns the smaller of the two players' least optimal patiences in one game.
- A. Kolpakov, [Hadamard orders in short intervals](https://hexagonmath.org/2612.00445v3), Corollary 2, used for the sharp uniform logarithmic rates.

## Palomar status

Verified source-only release. The integrated proof snapshot passed local stock Lean and the 27-target stock Comparator: 13 original unconditional mathematical targets, seven historical conditional compatibility targets, and seven new unconditional sharp-rate targets. These statements remain byte-identical. Registry registration is pending; no Registry entry is claimed.

The library covers all 14 numbered mathematical statements and three independently source-audited ordinary bit-runtime guarantees, not additional Comparator targets:

- `Patience.Orders.Query.RectangleFinalSerialTM2.ordinary_bit_runtime`
- `Patience.Orders.Query.ChosenEntrySerialTM2.ordinary_selected_entry_runtime`
- `Patience.Orders.Query.BimatrixEntrySerialTM2.ordinary_bimatrix_entry_runtime`

These are fixed-parameter polynomial binary-input runtimes with exact physical outputs and charged readout. No full equilibrium-computation or whole-table bit-time theorem, effective universal numerical onset, or optimized density exponent is asserted.

## Local verification

Lean 4.37.1; Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The exact release source passed 12,720 warning-strict build jobs and 7,912 named project declarations using only standard axioms (or none). The separately checked OAI vendor census covers 4,467 declarations. All 1,492 final source-manifest entries and all 915 compared-source/config entries were authenticated. Eight inherited single trailing spaces were removed; all eight affected modules were rebuilt, and the full named axiom audit was byte-identical to the preceding audited output. The actual sandboxed stock Comparator accepted all 27 targets, all seven stages and the Lean default kernel.

Verified on 2026-12-24. SHA-256 receipts: warning-strict build 8cde0be3ad4a0064c1c7c776641db693dc5e68c162baaf5798c1f80e0029dd79; named audit af289b1d15b422aac913b4f9ae6d35c52bbeef8e9d9613b9b4200d32ff6cc5af; stock Comparator cfc0200e8ac222aa39be1abb451e709c2d39f72f69b137ef6476575c2b3e37ae.

To reproduce, use `lake build` and the pinned toolchain's stock Comparator with `comparator.json`; the 27 declaration names and permitted standard axioms are listed there. For warning-strict compilation use lake --no-cache --wfail build Patience; for statement comparison use lake comparator --json.

## Third-party sources and notices

- [OAI real Dirichlet L-zero gap proof](OAI/PROVENANCE.md), [Apache-2.0 license](OAI/LICENSE).
- [Nash fixed-point source provenance](NASH-PROVENANCE.md), [MIT license](NASH-UPSTREAM-LICENSE).
- [Butson short-Hadamard-order port provenance](BUTSON-PROVENANCE.md), [MIT license](UPSTREAM-BUTSON-LICENSE).

The vendor code is included with its original notices, not relicensed as newly authored.
