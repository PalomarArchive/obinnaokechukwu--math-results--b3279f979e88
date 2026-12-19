# A tight lower bound for Shellsort networks

## Abstract

A Shellsort network compares keys at one fixed distance per pass.
If each pass must sort its residue classes on every input reaching it,
can a choice of distances improve on Pratt's 1971 network? We show that on $n$ keys, sorting all inputs in
this model takes
$\Omega(n\log^2 n)$ comparators and depth $\Omega(\log^2 n)$,
even when the gaps repeat or occur in arbitrary order. This matches Pratt's construction. The previous
size lower bounds fell short by a factor of $\log\log n$ for decreasing
gaps and $(\log\log n)^2$ for arbitrary gaps. More generally, producing order at gap
$b$, for $1\le b\le n/2$, has optimal size $\Theta(n\log^2(n/b))$
and depth $\Theta(\log^2(n/b))$. Any such network that sorts all inputs with
$O(n\log^2 n)$ comparators needs $\Omega(\log^2 n)$ distinct gaps.

For each pass we count the most inversions it can face on an input
already ordered at all earlier gaps. Winding the positions around a
circle gives each pass an interval of circumferences on which it
can first separate two winding rates. Packing intervals on products
of circles and integrating over the circumference bounds the sum of
these separate worst cases. They need not occur on the same input,
so the bound does not determine the worst running time of adaptive
Shellsort.

**Paper:** [Hexagon](https://hexagonmath.org/2612.03996v1)

## Original problem sources

- Plaxton and Suel, [*Lower Bounds for Shellsort* (1997)](https://doi.org/10.1006/jagm.1996.0825), the earlier lower bound for arbitrary increment sequences.
- Cypher, [*A lower bound on the size of Shellsort sorting networks* (1993)](https://doi.org/10.1137/0222006), the decreasing-increments case.

## Palomar status

The formalization concerns complete-pass Shellsort networks, not the worst-case
running time of adaptive Shellsort. The compared statements cover the main
size-and-depth theorem, the inversion bound, and the distinct-gap conclusion.
All 21 original mathematical proof modules passed the local Lean 4.35.0
port. The three compared statements passed Comparator from the exact checked
exports, with the Lean, NanoDa, and con-ron kernels. Not registered with
Palomar.

## Local verification

From this directory on the pinned toolchain:

```sh
lake build
lake comparator --config comparator.json
```

The owner submits the full commit SHA and
`results/shellsort-networks/comparator.json` after making the repository public.
See [Palomar's submission guide](https://palomar-registry.org/how-to-submit).
