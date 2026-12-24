module
public import Patience.ButsonMajorFiniteSum

/-! # Summing the actual normalized pointwise errors in Lemma 8.5

The hypothesis is the pointwise analytic approximation from Theorem 2.1
on the literal centered intervals; there is no premise evaluating the
major-arc integral or asserting the ternary count. -/

@[expose] public section
namespace Patience.Sharp
open Set Finset MeasureTheory
noncomputable section

/-- The finite major-wave error and the omitted archimedean tail. -/
def smoothMajorPerCenterBound (C K U Q α ε : ℝ) (N q : ℕ) (coef : ℂ) : ℝ :=
  let t := -(3*(1-2*α+ε))
  (3*(C+K)^2*K)*U*(2*(q:ℝ)^(-t)/(N:ℝ)/(t-1)) +
    ‖coef‖*((N:ℝ)⁻¹*(2000*(Q/q)^(1-3*α)/(3*α-1)))

/-- Main term over the true finite modulus cutoff, with an explicit sum
of proved per-center error bounds. -/
theorem smoothMajor_truncated_assembly {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) (Q α y U K : ℝ),
      0<N → 1≤Q → 2*Q^2<(N:ℝ) → 0<α → α≤1 → 0≤U → U≤1 → 0≤K →
      1 < -(3*(1-2*α+ε)) →
      (∀ (q a : ℕ) [NeZero q], (q,a)∈smoothMajorReducedCenters Q →
        ∀ δ ∈ Icc (-Q/((q:ℝ)*N)) (Q/((q:ℝ)*N)),
          ‖smoothMajorNormalizedWave N y ((a:ℝ)/q+δ) -
            smoothMajorModel q α y (δ*N) (a:ZMod q)‖ ≤
            K*U*smoothMajorHeight N q δ^(1-2*α+ε)) →
      ‖(∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ) -
        (∑ q ∈ range (⌊Q⌋₊+1), smoothModulusConductor q N α y) *
          ((N:ℂ)⁻¹*(threeSmoothArchGamma α:ℂ))‖ ≤
      ∑ i ∈ smoothMajorReducedCenters Q,
        smoothMajorPerCenterBound C K U Q α ε N i.1 (smoothMajorNatCoefficient N i.1 i.2 α y) := by
  classical
  obtain ⟨C,hC,hper⟩ := smoothMajor_centered_arc_error he
  refine ⟨C,hC,?_⟩
  intro N Q α y U K hN hQ hsep ha ha1 hU hU1 hK ht happ
  let Γ := (N:ℂ)⁻¹*(threeSmoothArchGamma α:ℂ)
  let f (i : ℕ×ℕ) := smoothMajorCenteredIntegral N y Q i.1 i.2
  let g (i : ℕ×ℕ) := smoothMajorNatCoefficient N i.1 i.2 α y
  let s := smoothMajorReducedCenters Q
  change ‖_ - _*Γ‖ ≤ ∑ i ∈ s, smoothMajorPerCenterBound C K U Q α ε N i.1 (g i)
  rw [smoothMajorNormalized_integral_eq_centered_sum y hN hQ hsep,
    ← smoothMajorReducedCoefficient_sum N (zero_le_one.trans hQ) α y]
  change ‖(∑ i ∈ s, f i) - (∑ i ∈ s, g i)*Γ‖ ≤ _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  obtain ⟨q,a⟩ := i
  obtain ⟨hq,_,_,hcop⟩ := (mem_smoothMajorReducedCenters (zero_le_one.trans hQ) q a).mp hi
  let _ : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (a:ZMod q) := by simpa only [ZMod.isUnit_iff_coprime] using hcop
  have hD : 0 < Q/q := div_pos (zero_lt_one.trans_le hQ) (by exact_mod_cast hq)
  have happ' : ∀ δ ∈ Icc (-(Q/q)/(N:ℝ)) ((Q/q)/(N:ℝ)),
      ‖smoothMajorNormalizedWave N y ((a:ℝ)/q+δ) -
        smoothMajorModel q α y (δ*N) (a:ZMod q)‖ ≤
          K*U*smoothMajorHeight N q δ^(1-2*α+ε) := by
    intro δ
    simp only [← neg_div, div_div]
    exact happ q a hi δ
  have hc : smoothMajorComplexCoefficient N q α y ((a:ℝ)/q) (a:ZMod q) = g (q,a) := by
    rw [smoothMajorComplexCoefficient_eq_frequency]
    simp only [g, smoothMajorNatCoefficient, dite_eq_right hq.ne']
  have H := hper N q α y ((a:ℝ)/q) (Q/q) U K hN ha ha1 hD hU hU1 hK ht (a:ZMod q) hu happ'
  simp only [hc, ← neg_div, div_div] at H
  change ‖f (q,a) - g (q,a)*Γ‖ ≤ smoothMajorPerCenterBound C K U Q α ε N q (g (q,a))
  simpa only [smoothMajorPerCenterBound,smoothMajorCenteredIntegral,
    smoothMajorNormalizedIntegrand,Γ,f,div_div,neg_neg] using H

end
end Patience.Sharp
