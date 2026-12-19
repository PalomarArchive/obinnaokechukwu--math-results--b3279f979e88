module

public import GraphSpectrum.Minimal.Auxiliary
public import GraphSpectrum.Delay

@[expose] public section

/-!
# Minimal points and lexicographic multiplication (Theorem 1.4)

Failure of the reverse product comparison at a minimal point would give a
strict auxiliary capacity gap, contrary to the one-block delay lemma.
-/

namespace GraphSpectrum

theorem minimal_lex_strong {g : Graph → ℝ} (hg : g ∈ minimals) (X Y : Graph) :
    g (X.lex Y) = g (X.strong Y) := by
  have gs : IsSpectral g := hg.1
  apply le_antisymm (gs.mono (X.lex_le_strong Y))
  by_contra! h
  have hc := ((gs.nonneg _).trans_lt h).trans_le (gs.le_card _)
  have hn : Nonempty (X.strong Y).V :=
    Fintype.card_pos_iff.1 (by exact_mod_cast hc : 0 < (X.strong Y).card)
  obtain ⟨x,y⟩ := hn
  have hh : Nonempty (X.lex Y).V := ⟨(x,y)⟩
  have hs : Nonempty (X.strong Y).V := ⟨(x,y)⟩
  obtain ⟨Z,hZ,hgap⟩ := auxiliary_witness hs hh hg zero_lt_one ((one_lt_div (gs.pos hh)).2 h)
  have hyz : Nonempty ((X.lex Y).strong Z).V := ⟨((x,y),Classical.choice hZ)⟩
  rw [delay ⟨x⟩ ⟨y⟩ hZ, div_self (Graph.capacity_pos hyz).ne'] at hgap
  exact lt_irrefl _ hgap

/-- The minorant in the first clause is chosen *before* the two graph
arguments; the second clause applies to every minimal spectral point. -/
theorem minimal_products :
    (∀ f ∈ spectrum, ∃ g ∈ spectrum, ∀ X Y : Graph, g (X.strong Y) ≤ f (X.lex Y)) ∧
    ∀ g ∈ minimals, ∀ X Y : Graph, g (X.lex Y) = g X * g Y := by
  constructor
  · intro f hf
    obtain ⟨g,hg,hgf⟩ := minimal_below hf
    exact ⟨g,hg.1,fun X Y => (minimal_lex_strong hg X Y).ge.trans (hgf _)⟩
  · intro g hg X Y
    exact (minimal_lex_strong hg X Y).trans ((show IsSpectral g from hg.1).mul X Y)

end GraphSpectrum
