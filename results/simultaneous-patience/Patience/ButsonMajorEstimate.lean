module
public import Patience.ButsonMajorErrorBound
public import Patience.ButsonAnalyticArcAssembly

/-! # Source Lemma 8.5 reduction to the pointwise Theorem 2.1 wave estimate -/

@[expose] public section
namespace Patience.Sharp
open Set Finset MeasureTheory Real
noncomputable section

/-- The literal source pointwise normalized approximation on each reduced
major arc. The interval centered at zero includes its negative offsets. -/
def SmoothMajorWaveApprox (N : ℕ) (Q α y U K ε : ℝ) : Prop :=
  ∀ (q a : ℕ) [NeZero q], (q,a)∈smoothMajorReducedCenters Q →
    ∀ δ ∈ Icc (-Q/((q:ℝ)*N)) (Q/((q:ℝ)*N)),
      ‖smoothMajorNormalizedWave N y ((a:ℝ)/q+δ) -
        smoothMajorModel q α y (δ*N) (a:ZMod q)‖ ≤
          K*U*smoothMajorHeight N q δ^(1-2*α+ε)

/-- From the actual normalized pointwise estimate, the completed major
union has the full singular series and Archimedean factor, with explicit
cutoff error. This conclusion does not assume any integrated estimate. -/
theorem smoothMajor_full_assembly {b ε K : ℝ}
    (he : 0<ε) (hb : 2+3*ε<3*b) (ht : 5+3*ε<6*b)
    (hb₁ : b≤1) (hK : 0≤K) :
    ∃ M : ℝ, 0<M ∧ ∀ (N : ℕ) (Q α y U : ℝ),
      0<N → 2≤Q → 2*Q^2<(N:ℝ) → b≤α → α≤1 → 0≤U → U≤1 →
      SmoothMajorWaveApprox N Q α y U K ε →
      ‖(∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ) -
        (N:ℂ)⁻¹*smoothSourceArchFactor α*smoothSourceArithmeticFactor N α y‖ ≤
      M/(N:ℝ)*(U+Q^(2-3*α+3*ε)) := by
  have hb₀ : 0<b := by linarith
  obtain ⟨C,_,hC⟩ := smoothMajor_truncated_assembly he
  obtain ⟨B,hB,hBnd⟩ := smoothMajorPerCenterBound_sum he ht C K hK
  obtain ⟨D,hD,hTail⟩ := smoothModulusConductor_truncated_euler
    (show 0<3*ε by positivity) hb
  obtain ⟨G₀,G,hG₀,hGh⟩ := threeSmoothArchGamma_uniform hb₀ hb₁
  have hG : 0<G := hG₀.trans_le ((hGh b ⟨le_refl _,hb₁⟩).1.trans (hGh b ⟨le_refl _,hb₁⟩).2)
  refine ⟨B+D*G,by positivity,?_⟩
  intro N Q α y U hN hQ hsep hα hα₁ hU hU₁ hw
  let J := ∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ
  let S := ∑ q ∈ range (⌊Q⌋₊+1), smoothModulusConductor q N α y
  let T := smoothSourceArithmeticFactor N α y
  let A := (N:ℂ)⁻¹*(threeSmoothArchGamma α : ℂ)
  let r := Q^(2-3*α+3*ε)
  have hr : 0≤r := rpow_nonneg (by linarith) _
  have ha : 2/3<α := by linarith
  have hN₀ : (0:ℝ)<N := by exact_mod_cast hN
  have htrunc : ‖J-S*A‖ ≤ B/(N:ℝ)*(U+r) :=
    (hC N Q α y U K hN (by linarith) hsep (by linarith) hα₁ hU hU₁ hK (by linarith) hw).trans
      (hBnd N Q α y U hN (by linarith) hα hα₁ hU)
  have hτ : ‖S-T‖ ≤ D*r := by
    unfold T smoothSourceArithmeticFactor
    rw [smoothModulusConductor_euler_tprod N ha hα₁ y]
    exact hTail Q hQ N α y hα hα₁
  have hA : ‖A‖ ≤ G/(N:ℝ) := by
    unfold A
    rw [norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (threeSmoothArchGamma_pos (by linarith)),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hGh α ⟨hα,hα₁⟩).2 (by positivity)
  have hdiff : ‖S*A-T*A‖ ≤ D*r*(G/(N:ℝ)) := by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul hτ hA (norm_nonneg _) (by positivity)
  change ‖J-(N:ℂ)⁻¹*smoothSourceArchFactor α*T‖ ≤ _
  rw [smoothSourceArchFactor,smoothArch_singular_eq_gamma ha hα₁]
  rw [show (N:ℂ)⁻¹*(threeSmoothArchGamma α:ℂ)*T = T*A by unfold A; ring]
  calc
    _ ≤ ‖J-S*A‖ + ‖S*A-T*A‖ := by
      rw [show J-T*A=(J-S*A)+(S*A-T*A) by ring]
      exact norm_add_le _ _
    _ ≤ B/(N:ℝ)*(U+r) + D*r*(G/(N:ℝ)) := add_le_add htrunc hdiff
    _ ≤ (B+D*G)/(N:ℝ)*(U+r) := by
      have hz : 0≤D*G/(N:ℝ)*U := by positivity
      linarith only [show ((B+D*G)/(N:ℝ)*(U+r)) =
        B/(N:ℝ)*(U+r) + D*r*(G/(N:ℝ))+ D*G/(N:ℝ)*U by ring,hz]

end
end Patience.Sharp
