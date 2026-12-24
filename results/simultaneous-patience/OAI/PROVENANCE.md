# Primitive real Dirichlet L-zero gap formalization

These Lean sources come from OpenAI's public formalization repository at
[commit `25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).
They are distributed under Apache License 2.0 (see [LICENSE](LICENSE)).
Only the 201 source modules imported by
`OAI.NumberTheory.SiegelZeros.Conclusions.Theorem` are included.
The target theorem is
`OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap`.

The original target source has SHA-256
`e9444a0cbee391a4443ebddd3ccf0a70aa857e0122321421ec984e748f9098bf`.
Porting to Lean 4.37.1 / Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` adapts 31 files for
source compatibility. The module-system pass preserves module paths,
declaration namespaces, imported names and import order (with explicit Mathlib imports restored where the module system requires them), and the proof
bodies from that port apart from enclosing one private proof argument in a local tactic block. It makes the original legacy public visibility
explicit with module headers, public imports, and exposed public sections.
Every changed file carries a notice.

This public formalization is not identified here as a peer-reviewed
publication. It proves a gap for real zeros of actual primitive,
nonprincipal, real Dirichlet characters. It does not by itself assert
a complex zero-free region.
