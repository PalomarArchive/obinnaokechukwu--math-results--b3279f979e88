module

public import GraphSpectrum.Minimal.Auxiliary
public import GraphSpectrum.Packing

@[expose] public section

/-!
# Universality and the closure criterion (§8.1)

For the converse closure assertion we use the compact closure of the minimal
points. If the packing point is missing, finitely many strict coordinate gaps
cover the closure. Their disjoint union then has a strict gap even at its
maximizer on that closure, which contradicts the claimed supremum.
-/

namespace GraphSpectrum

private theorem universal_iff_nonempty {G : Graph} (hG : Nonempty G.V) :
    (∀ Z : Graph, Nonempty Z.V → (G.strong Z).capacity = G.capacity * Z.capacity) ↔
    ∀ g ∈ minimals, g G = G.capacity := by
  constructor
  · intro h g hg
    have gs : IsSpectral g := hg.1
    apply le_antisymm _ (gs.capacity_le G)
    by_contra! hlt
    have h₁ : Nonempty (Graph.edgeless 1).V := ⟨⟨0,Nat.one_pos⟩⟩
    have hc : G.capacity < g G / g (Graph.edgeless 1) := by simpa [gs.unit]
    obtain ⟨Z,hZ,hgap⟩ := auxiliary_witness hG h₁ hg (Graph.capacity_pos hG) hc
    have he := (((Graph.edgeless 1).strong_comm Z).trans Z.strong_one).capacity_eq
    rw [h Z hZ, he, mul_div_cancel_right₀ _ (Graph.capacity_pos hZ).ne'] at hgap
    exact lt_irrefl _ hgap
  · intro h Z hZ
    have hp : Nonempty (G.strong Z).V := ⟨(Classical.choice hG, Classical.choice hZ)⟩
    obtain ⟨g,hg,he⟩ := (capacity_minimal hp).1
    obtain ⟨f,hf,he'⟩ := (capacity_minimal hZ).1
    have gs : IsSpectral g := hg.1
    have fs : IsSpectral f := hf.1
    change g (G.strong Z) = _ at he
    change f Z = _ at he'
    apply le_antisymm
    · exact (fs.capacity_le _).trans (by rw [fs.mul, h f hf, he'])
    · rw [← he, gs.mul, h g hg]
      exact mul_le_mul_of_nonneg_left (gs.capacity_le _) G.capacity_nonneg

private theorem empty_value {G : Graph} (h : ¬ Nonempty G.V) {f : Graph → ℝ}
    (hf : IsSpectral f) : f G = 0 := by
  have hc : G.card = 0 := Nat.eq_zero_of_le_zero
    (le_of_not_gt (fun hp => h (Fintype.card_pos_iff.1 hp)))
  exact le_antisymm (by simpa [hc] using hf.le_card G) (hf.nonneg G)

private theorem empty_capacity {G : Graph} (h : ¬ Nonempty G.V) : G.capacity = 0 :=
  ((packing_spectral.capacity_le G).trans_eq (empty_value h packing_spectral)).antisymm
    G.capacity_nonneg

/-- Universality is tested on nonempty auxiliaries, with no restriction
on the graph being tested. For an empty graph both sides hold at zero. -/
theorem universal_iff (G : Graph) :
    (∀ Z : Graph, Nonempty Z.V → (G.strong Z).capacity = G.capacity * Z.capacity) ↔
    ∀ g ∈ minimals, g G = G.capacity := by
  by_cases h : Nonempty G.V
  · exact universal_iff_nonempty h
  constructor
  · intro _ g hg
    exact (empty_value h hg.1).trans (empty_capacity h).symm
  · intro _ Z _
    rw [empty_capacity h, zero_mul]
    exact empty_capacity (G := G.strong Z) (fun hz => h ⟨hz.some.1⟩)

/-- Λ is zero on the empty graph; extend the formula without dividing by
the value of any empty auxiliary graph. -/
theorem lambda_minimal_all (G : Graph) :
    auxiliaryValue G = sSup ((fun f : Graph → ℝ => f G) '' minimals) := by
  by_cases h : Nonempty G.V
  · exact lambda_minimal h
  have hz (Z : Graph) : (G.strong Z).capacity = 0 :=
    empty_capacity (G := G.strong Z) (fun hp => h ⟨hp.some.1⟩)
  unfold auxiliaryValue
  congr 1
  ext q
  constructor
  · rintro ⟨Z,_,rfl⟩
    obtain ⟨f,hf⟩ := minimals_nonempty
    exact ⟨f,hf, by rw [hz, zero_div]; exact empty_value h hf.1⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨Graph.edgeless 1, ⟨⟨0,Nat.one_pos⟩⟩,
      by rw [hz, zero_div]; exact empty_value h hf.1⟩

theorem packing_closure_iff :
    (∀ G : Graph, auxiliaryValue G = G.kappa) ↔ Graph.kappa ∈ closure minimals := by
  have sub : closure minimals ⊆ spectrum := closure_minimal (fun _ h => h.1) spectrum_closed
  have comp := spectrum_compact.of_isClosed_subset isClosed_closure sub
  constructor
  · intro h
    by_contra hnk
    let gap := fun A : Graph => {f : Graph → ℝ | f A < A.kappa}
    have cover : closure minimals ⊆ ⋃ A, gap A := by
      intro f hf
      apply Set.mem_iUnion.2
      by_contra hn
      have he : f = Graph.kappa := by
        funext A
        refine le_antisymm (spectral_le_packing (sub hf) A) (le_of_not_gt ?_)
        exact fun hp => hn ⟨A, hp⟩
      exact hnk (he ▸ hf)
    obtain ⟨s,hs⟩ := comp.elim_finite_subcover gap
      (fun i => isOpen_lt (continuous_apply i) continuous_const) cover
    obtain ⟨Z,hZ⟩ := disjoint_sum s id
    have hc : ContinuousOn (fun f : Graph → ℝ => f Z) (closure minimals) :=
      (continuous_apply Z).continuousOn
    obtain ⟨g,hg,hm⟩ := comp.exists_isMaxOn (minimals_nonempty.mono subset_closure) hc
    have hgap : g Z < Z.kappa := by
      rw [hZ g (sub hg), hZ Graph.kappa packing_spectral]
      apply Finset.sum_lt_sum (fun i _ => spectral_le_packing (sub hg) _)
      obtain ⟨A,hA,hgap⟩ := Set.mem_iUnion₂.1 (hs hg)
      exact ⟨A,hA,hgap⟩
    have hle : Z.kappa ≤ g Z := by
      rw [← h Z, lambda_minimal_all]
      apply csSup_le (minimals_nonempty.image _)
      rintro _ ⟨f,hf,rfl⟩
      exact hm (subset_closure hf)
    exact hgap.not_ge hle
  · intro hk G
    rw [lambda_minimal_all]
    let S := (fun f : Graph → ℝ => f G) '' minimals
    have hb : ∀ y ∈ S, y ≤ G.kappa := by
      rintro _ ⟨f,hf,rfl⟩
      exact spectral_le_packing hf.1 G
    refine le_antisymm (csSup_le (minimals_nonempty.image _) hb) ?_
    have hc : IsClosed {f : Graph → ℝ | f G ≤ sSup S} :=
      isClosed_le (continuous_apply G) continuous_const
    have hinc : minimals ⊆ {f : Graph → ℝ | f G ≤ sSup S} := fun f hf =>
      le_csSup (show BddAbove S from ⟨_,hb⟩) ⟨f,hf,rfl⟩
    exact closure_minimal hinc hc hk

end GraphSpectrum
