# Local density of sets with unique sums

Obinna Okechukwu. [Read the LaTeX manuscript](paper/unique-sums-local-density.tex).

The paper constructs a pair with unique sums and positive counts in all short
relative intervals, characterizes the simultaneous dyadic-shell count profiles,
and proves the optimal fourth-root exponent in the density tradeoff.

## Palomar status

The original Lean project proved all three theorems and four corollaries on
Lean 4.34.1. This package is **not yet ready to submit**. The target toolchain is
Lean 4.35.0; port the proof modules and recheck them on the matched Mathlib
release. Do not interpret the toolchain file as proof of a successful port.

The selected project directory will be `results/unique-sums-local-density`.
Before marking it ready:

1. Pin the Mathlib commit and Lake manifest in this directory; build locally.
2. Put the faithful statement surface in `Challenge.lean` and the corresponding
   proved statements in `Solution.lean`. Keep the Challenge import closure
   within the current Palomar policy.
3. Run the module and axiom checks and local Comparator with
   `comparator.json`. Record exactly which headline declarations passed.
4. Complete `formalization.yaml`, including provenance, automation, fidelity
   and review status. The repository root must carry the owner's chosen license.
5. After the owner makes the repository public, submit this project's
   `comparator.json` with the exact pushed 40-character commit SHA.
   See [Palomar's submission guide](https://palomar-registry.org/how-to-submit).

## Build the manuscript

From this directory, copy the standalone TeX file to a clean build directory
and run `pdflatex -no-shell-escape -halt-on-error unique-sums-local-density.tex`
three times. The PDF is a build output, not part of this source snapshot.
