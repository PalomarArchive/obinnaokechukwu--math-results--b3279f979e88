module

public import GraphSpectrum.Parameters
public import GraphSpectrum.Counts
public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-!
# Fixed spectral points in Proposition 7.2

Partitioning tags makes the value of a blow-up subadditive in its tag count.
The normalized values have one positive limit, even along the larger tag counts
in the target graphs.
-/

open Filter Topology

namespace GraphSpectrum

private theorem blowup_add_compare (G : Graph) (m n : ℕ) :
    G.blowup (m + n) ≼ (G.blowup m).add (G.blowup n) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  refine ⟨fun p => Equiv.prodSumDistrib G.V (Fin m) (Fin n) (p.1, e.symm p.2), ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp only [Equiv.symm_apply_apply,
    Equiv.prodSumDistrib_apply_left, Equiv.prodSumDistrib_apply_right]
  · erw [Graph.conf_add_ll, Graph.conf_blowup, Graph.conf_blowup]
    exact Or.imp_right (congrArg (Prod.map id (e ∘ Sum.inl)))
  · exact fun h => absurd h (Graph.not_conf_add_lr _ _)
  · exact fun h => absurd h (Graph.not_conf_add_rl _ _)
  · erw [Graph.conf_add_rr, Graph.conf_blowup, Graph.conf_blowup]
    exact Or.imp_right (congrArg (Prod.map id (e ∘ Sum.inr)))

private theorem normalized_blowup_limit (G : Graph) {f : Graph → ℝ} (hf : IsSpectral f) :
    ∃ L : ℝ, G.capacity ≤ L ∧
      Tendsto (fun n : ℕ => f (G.blowup n) / n) atTop (𝓝 L) := by
  have hsub : Subadditive (fun n => f (G.blowup n)) := by
    intro m n
    exact (hf.mono (blowup_add_compare G m n)).trans_eq (hf.add _ _)
  have hlim := hsub.tendsto_lim (by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hf.nonneg _) (Nat.cast_nonneg _))
  refine ⟨_, ge_of_tendsto hlim ?_, hlim⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  simpa only [Graph.blowup, hf.edgeless] using (spectral_sandwich hf G (Graph.edgeless n)).1

/-- For each fixed spectral point, the simulation ratio tends to one. -/
theorem pointwise_fixed {G : Graph} (hG : Nonempty G.V) :
    ∀ f ∈ spectrum, Tendsto (fun l => f (pointwiseSource G l) / f (pointwiseTarget G l))
      atTop (𝓝 1) := by
  intro f hf
  change IsSpectral f at hf
  obtain ⟨L, hL, hlim⟩ := normalized_blowup_limit G hf
  have hpos := (Graph.capacity_pos hG).trans_le hL
  have hindex : Tendsto (fun l : ℕ => l * 2 ^ l) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun l => Nat.le_mul_of_pos_right l (by positivity)) tendsto_id
  have hratio := hlim.div (hlim.comp hindex) hpos.ne'
  rw [div_self hpos.ne'] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  simp only [Pi.div_apply, Function.comp_apply, pointwiseSource, pointwiseTarget,
    hf.copies, Nat.cast_mul]
  rw [div_div_eq_mul_div, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hl.ne'), mul_comm]

/-- The largest rate lower bound from any fixed nonempty finite list tends to zero. -/
theorem pointwise_finite {G : Graph} (hG : Nonempty G.V) :
    ∀ S : Finset (Graph → ℝ), S.Nonempty → (∀ f ∈ S, f ∈ spectrum) →
      Tendsto (fun l => sSup ((fun f : Graph → ℝ =>
        Real.logb 2 (max 1 (f (pointwiseSource G l) / f (pointwiseTarget G l)))) '' (S : Set _)))
        atTop (𝓝 0) := by
  intro S hS hs
  let r (l : ℕ) (f : Graph → ℝ) :=
    Real.logb 2 (max 1 (f (pointwiseSource G l) / f (pointwiseTarget G l)))
  have hlim (f) (hf : f ∈ S) : Tendsto (fun l => r l f) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).max (pointwise_fixed hG f (hs f hf))
    rw [max_self] at h
    simpa only [r, Real.logb_one] using h.logb (b := 2) one_ne_zero
  refine tendsto_def.mpr fun U hU => ?_
  have hall : ∀ᶠ l in atTop, ∀ f ∈ S, r l f ∈ U :=
    (eventually_all_finset S).mpr fun f hf => (hlim f hf).eventually hU
  filter_upwards [hall] with l hl
  obtain ⟨f, hf, heq⟩ :=
    ((Finset.coe_nonempty.mpr hS).image (r l)).csSup_mem (S.finite_toSet.image _)
  change sSup (r l '' (S : Set _)) ∈ U
  rw [← heq]
  exact hl f hf

end GraphSpectrum
