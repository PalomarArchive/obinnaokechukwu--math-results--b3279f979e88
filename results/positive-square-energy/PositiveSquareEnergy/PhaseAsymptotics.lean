module

public import PositiveSquareEnergy.CutDeterminant

@[expose] public section

/-!
# Estimates for the phase integral and the two-copy construction

The scalar integrand of `lem:phase` is bounded at zero and decays quadratically.
In `lem:copies`, the Schur increments decay at least linearly in the reciprocal
parameter. Each principal argument tends to zero individually.
-/

namespace PositiveSquareEnergy

open Matrix Filter Topology Asymptotics
open Complex (I)

/-- Both pointwise estimates for the corrected integrand in `lem:phase`. -/
theorem abs_arctan_remainder_le (a : ℝ) {t : ℝ} (ht : 0 < t) :
    |t * Real.arctan (a / t) - a| ≤ |a| ∧
    |t * Real.arctan (a / t) - a| ≤ |a| ^ 3 / t ^ 2 := by
  have hpos (u : ℝ) (hu : 0 ≤ u) :
      |t * Real.arctan (u / t) - u| ≤ u ∧
      |t * Real.arctan (u / t) - u| ≤ u ^ 3 / t ^ 2 := by
    have hq := div_nonneg hu ht.le
    have lower : u / t / (1 + (u / t) ^ 2) ≤ Real.arctan (u / t) := by
      calc
        _ = Real.sin (Real.arctan (u / t)) * Real.cos (Real.arctan (u / t)) := by
          rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one,
            ← sq, Real.sq_sqrt (by positivity)]
        _ ≤ Real.sin (Real.arctan (u / t)) :=
          mul_le_of_le_one_right (Real.sin_arctan_nonneg.mpr hq) (Real.cos_le_one _)
        _ ≤ _ := Real.sin_le (Real.arctan_nonneg.mpr hq)
    have upper := mul_le_mul_of_nonneg_left (Real.arctan_le_self hq) ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at upper
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr upper)]
    refine ⟨sub_le_self _ (mul_nonneg ht.le (Real.arctan_nonneg.mpr hq)), ?_⟩
    calc
      _ ≤ u - t * (u / t / (1 + (u / t) ^ 2)) := by gcongr
      _ = u ^ 3 / (t ^ 2 + u ^ 2) := by
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg u))
  rcases le_total 0 a with ha | ha
  · simpa only [abs_of_nonneg ha] using hpos a ha
  · have he : t * Real.arctan (-a / t) - -a = -(t * Real.arctan (a / t) - a) := by
      rw [neg_div, Real.arctan_neg]
      ring
    simpa only [he, abs_neg, abs_of_nonpos ha] using hpos (-a) (neg_nonneg.mpr ha)

/-- The endpoint estimates for every real eigenvalue, including zero. -/
theorem arctan_remainder_isBigO (a : ℝ) :
    (fun t : ℝ => t * Real.arctan (a / t) - a) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) ∧
    (fun t : ℝ => t * Real.arctan (a / t) - a) =O[atTop] (fun t => 1 / t ^ 2) := by
  constructor
  · refine IsBigO.of_bound |a| ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using (abs_arctan_remainder_le a ht).1
  · refine IsBigO.of_bound (|a| ^ 3) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / t ^ 2),
      ← mul_div_assoc, mul_one]
    exact (abs_arctan_remainder_le a ht).2

variable {U J : Type*} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]

/-- The Schur increment is bounded by the squared column length divided by t. -/
theorem norm_rootIncrement_le (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ)
    {t : ℝ} (ht : 0 < t) :
    ‖rootIncrement C b t‖ ≤ (∑ i, ‖b i‖ ^ 2) / t := by
  let x := (phaseMatrix C t)⁻¹ *ᵥ b
  have hx : phaseMatrix C t *ᵥ x = b := by
    have hd := isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero C hC ht)
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have he : t * (∑ i, ‖x i‖ ^ 2) = (rootIncrement C b t).re := by
    have him : (star x ⬝ᵥ (C *ᵥ x)).im = 0 := hC.im_star_dotProduct_mulVec_self x
    have hxx : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    change _ = (star b ⬝ᵥ x).re
    rw [star_dotProduct b x, Complex.star_def, Complex.conj_re, ← hx, phaseMatrix,
      add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.I_mul_re, him, neg_zero, add_zero, hxx]
  have hcs : ‖rootIncrement C b t‖ ^ 2 ≤ (∑ i, ‖b i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖b i‖) (fun i => ‖x i‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖∑ i, star (b i) * x i‖ ≤ _
    simpa only [norm_mul, norm_star] using
      norm_sum_le Finset.univ (fun i => star (b i) * x i)
  by_cases hz : rootIncrement C b t = 0
  · rw [hz, norm_zero]
    positivity
  · refine (le_div_iff₀ ht).mpr (le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hz))
    calc
      _ = t * ‖rootIncrement C b t‖ ^ 2 := by ring
      _ ≤ t * ((∑ i, ‖b i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs ht.le
      _ = (∑ i, ‖b i‖ ^ 2) * (rootIncrement C b t).re := by rw [mul_left_comm, he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)

/-- Inverse-linear decay of the increment in `eq:schur`. -/
theorem rootIncrement_isBigO (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ) :
    rootIncrement C b =O[atTop] (fun t => 1 / t) := by
  refine IsBigO.of_bound (∑ i, ‖b i‖ ^ 2) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / t), ← mul_div_assoc, mul_one]
  exact norm_rootIncrement_le C hC b ht

/-- The principal arguments of the original and copied root scalars in `lem:copies`. -/
theorem tendsto_arg_commonRootDiagonal_add (A : Matrix U U ℂ) (hA : A.IsHermitian)
    (r : U) (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ) :
    Tendsto (fun t => (commonRootDiagonal A r t + rootIncrement C b t).arg) atTop (𝓝 0) ∧
    Tendsto (fun t => (commonRootDiagonal A r t + ((rootIncrement C b t).re : ℂ)).arg)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hc := (rootIncrement_isBigO C hC b).trans_tendsto hi
  have ha := (rootIncrement_isBigO _ (hA.submatrix (fun i : {i // i ≠ r} => i.val))
    (fun i => A i.val r)).trans_tendsto hi
  have arg_limit (z : ℝ → ℂ) (hz : Tendsto z atTop (𝓝 0)) :
      Tendsto (fun t : ℝ => ((t : ℂ) + z t).arg) atTop (𝓝 0) := by
    have hr : Tendsto (fun t => t + (z t).re) atTop atTop :=
      tendsto_id.atTop_add ((Complex.continuous_re.tendsto 0).comp hz)
    have hq := ((Complex.continuous_im.tendsto 0).comp hz).div_atTop hr
    have hlim := (Real.continuous_arctan.tendsto 0).comp hq
    rw [Real.arctan_zero] at hlim
    apply hlim.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with t ht
    rw [arg_eq_arctan_of_re_pos _ (by simpa using ht)]
    simp
  unfold commonRootDiagonal
  simp only [add_assoc]
  constructor
  · apply arg_limit
    simpa only [add_zero] using ha.add hc
  · apply arg_limit
    simpa only [Function.comp_def, Complex.zero_re, Complex.ofReal_zero, add_zero] using
      ha.add ((Complex.continuous_re.tendsto 0).comp hc).ofReal

/-- Derivative in the imaginary coordinate at fixed positive real part in `lem:copies`. -/
theorem hasDerivAt_arg_ofReal_add_I_mul {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ((a : ℂ) + I * (u : ℂ)).arg) (a / (a ^ 2 + s ^ 2)) s ∧
    0 ≤ a / (a ^ 2 + s ^ 2) ∧ a / (a ^ 2 + s ^ 2) ≤ 1 / a := by
  have harg : (fun u : ℝ => ((a : ℂ) + I * (u : ℂ)).arg) =
      (fun u : ℝ => Real.arctan (u / a)) := by
    funext u
    rw [arg_eq_arctan_of_re_pos _ (by simpa using ha)]
    simp
  rw [harg]
  refine ⟨?_, by positivity, ?_⟩
  · convert ((hasDerivAt_id' s).div_const a).arctan using 1
    field_simp
  · rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [sq_nonneg s]

end PositiveSquareEnergy
