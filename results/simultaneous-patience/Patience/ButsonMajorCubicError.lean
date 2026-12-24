module
public import Patience.ButsonMajorWaveEnvelope
public import Patience.ButsonAnalyticArcs

/-! # Exact pointwise cubic error reduction in §8.1

Only the normalized wave approximation from Theorem 2.1 is supplied.
The model bound is the actual checked Lemmas 4.1–4.2. Cubing preserves
one factor of the error parameter, as required in Lemma 8.5. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- Pointwise height at a major center with actual signed offset. -/
def smoothMajorHeight (N q : ℕ) (δ : ℝ) : ℝ :=
  (q:ℝ)*(1+|δ*(N:ℝ)|)

/-- The actual normalized degree-one wave used in Theorem 2.1. -/
def smoothMajorNormalizedWave (N : ℕ) (y θ : ℝ) : ℂ :=
  smoothCircleWave N y θ / ((friables N y).card : ℂ)

private theorem cube_sub_norm_le (z w : ℂ) (B : ℝ)
    (hB : 0≤B) (hz : ‖z‖≤B) (hw : ‖w‖≤B) :
    ‖z^3-w^3‖ ≤ 3*B^2*‖z-w‖ := by
  rw [show z^3-w^3=(z-w)*(z^2+(z*w+w^2)) by ring,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖z^2‖+‖z*w+w^2‖ := norm_add_le _ _
    _ ≤ ‖z^2‖+(‖z*w‖+‖w^2‖) := add_le_add_right (norm_add_le _ _) _
    _ ≤ B^2+(B*B+B^2) := by
      rw [norm_pow,norm_mul,norm_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz _) <|
        add_le_add (mul_le_mul hz hw (norm_nonneg _) hB)
          (pow_le_pow_left₀ (norm_nonneg _) hw _)
    _ = _ := by ring

/-- The actual cubed integrand error, conditional on the pointwise
normalized difference in Theorem 2.1 at this rational arc center. -/
theorem smoothMajor_normalized_cubic_error {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N q : ℕ) [NeZero q] (α y θ δ U K : ℝ),
        0<α → α≤1 → 0≤U → U≤1 → 0≤K → ∀ a : ZMod q, IsUnit a →
      ‖smoothMajorNormalizedWave N y θ - smoothMajorModel q α y (δ*N) a‖ ≤
        K*U*(smoothMajorHeight N q δ)^(1-2*α+ε) →
      ‖smoothCircleChar (-(N:ℝ)*θ) *
        (smoothMajorNormalizedWave N y θ)^3 -
        smoothCircleChar (-(N:ℝ)*θ) * (smoothMajorModel q α y (δ*N) a)^3‖ ≤
        (3*(C+K)^2*K)*U*(smoothMajorHeight N q δ)^(3*(1-2*α+ε)) := by
  obtain ⟨C,hC,h⟩ := smoothMajorModel_norm_le he
  refine ⟨C,hC,?_⟩
  intro N q _ α y θ δ U K ha ha1 hU hU1 hK a hunit hdiff
  let H := smoothMajorHeight N q δ
  let r := 1-2*α+ε
  let W := H^r
  let z := smoothMajorNormalizedWave N y θ
  let w := smoothMajorModel q α y (δ*N) a
  have hH : 1≤H := by
    have hq : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    unfold H smoothMajorHeight
    exact one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg (δ*(N:ℝ))])
  have hW : 0≤W := rpow_nonneg (zero_le_one.trans hH) _
  have hw : ‖w‖ ≤ C*W := by
    have hm : ‖w‖ ≤ C*H^(-α+ε) := h q α y _ ha ha1 a hunit
    exact hm.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hH (show -α+ε≤r by dsimp [r]; linarith)) hC.le)
  have hdiff' : ‖z-w‖ ≤ (K*U)*W := hdiff
  have hD : ‖z-w‖ ≤ K*W := hdiff'.trans <| mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK hU1) hW
  have hz : ‖z‖ ≤ (C+K)*W := by
    calc
      ‖z‖ = ‖(z-w)+w‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by rw [add_mul,add_comm (C*W)]; exact add_le_add hD hw
  have hw' : ‖w‖ ≤ (C+K)*W :=
    hw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) hW)
  have hB : 0≤(C+K)*W := mul_nonneg (add_nonneg hC.le hK) hW
  let phase := smoothCircleChar (-(N:ℝ)*θ)
  have hphase : ‖phase‖=1 := by simp [phase,smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  change ‖phase*z^3-phase*w^3‖ ≤ _
  rw [← mul_sub,norm_mul,hphase,one_mul]
  calc
    _ ≤ 3*((C+K)*W)^2*‖z-w‖ := cube_sub_norm_le z w _ hB hz hw'
    _ ≤ 3*((C+K)*W)^2*((K*U)*W) :=
      mul_le_mul_of_nonneg_left hdiff' (by positivity)
    _ = (3*(C+K)^2*K)*U*W^3 := by ring
    _ = _ := by
      unfold W
      rw [← rpow_natCast (H^r) 3,← rpow_mul (zero_le_one.trans hH),mul_comm r]
      rfl

end
end Patience.Sharp
