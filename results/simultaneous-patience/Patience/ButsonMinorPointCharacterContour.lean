module
public import Patience.ButsonMinorPointCharacterDirichlet
public import Patience.ButsonMajorPerronContour

/-! # Actual character-weighted truncated Perron contour

Termwise integration in Harper, arXiv:1208.5992, Proposition 1 proof
(p. 11) and §3.3 (p. 16). The bound on each actual character coefficient
preserves the scalar majorant from the untwisted contour.
-/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory Real
noncomputable section

/-- Actual finite-height vertical integral for L(s,χ;y). -/
def smoothCharacterContour (x y a T : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ t in Icc (-T) T,
    Complex.exp (smoothPerronLine a t*(log x:ℂ))*
      smoothCharacterEuler y χ (smoothPerronLine a t)/smoothPerronLine a t

private theorem smoothCharacterLine_re (a t : ℝ) : (smoothPerronLine a t).re = a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem smoothCharacterLine_ne {a : ℝ} (ha : 0<a) (t : ℝ) :
    smoothPerronLine a t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [smoothCharacterLine_re,Complex.zero_re] at h'
  exact ha.ne' h'

/-- Exact scalar kernel expansion with the actual character coefficients. -/
theorem smoothCharacterContour_eq_tsum {x a : ℝ} (hx : 0<x) (ha : 0<a) (y T : ℝ)
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    smoothCharacterContour x y a T χ =
      ∑' n : Nat.factoredNumbers (saddlePrimes y),
        χ (n.val:ZMod m)*smoothPerronScalar a T (x/(n.val:ℝ)) := by
  let S := Icc (-T) T
  let μ := volume.restrict S
  let z := smoothPerronLine a
  let A (n : Nat.factoredNumbers (saddlePrimes y)) := χ (n.val:ZMod m)
  let F (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :=
    (Complex.exp (z t*(log x:ℂ)) / z t * smoothPerronGeo n.val (z t))*A n
  have hn₀ (n : Nat.factoredNumbers (saddlePrimes y)) : (0:ℝ)<n.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have hna (t : ℝ) : 0<(z t).re := by rwa [smoothCharacterLine_re]
  have hzcont : Continuous z := by unfold z smoothPerronLine; fun_prop
  have hFcont (n) : Continuous (F n) := by
    unfold F smoothPerronGeo
    apply Continuous.mul _ continuous_const
    apply Continuous.mul
    · exact (by fun_prop : Continuous (fun t => Complex.exp (z t*(log x:ℂ)))).div
        hzcont (smoothCharacterLine_ne ha)
    · fun_prop
  have hInt (n) : Integrable (F n) μ := (hFcont n).continuousOn.integrableOn_Icc
  let B := x^a/a
  have hnorm (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :
      ‖F n t‖ ≤ B*((n.val:ℝ)^(-a)) := by
    have hzl : a≤‖z t‖ := by rw [← smoothCharacterLine_re a t]; exact Complex.re_le_norm _
    have hN : ‖smoothPerronGeo n.val (z t)‖ = (n.val:ℝ)^(-a) := by
      rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos (hn₀ n)]
      congr 1
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [smoothCharacterLine_re,mul_comm]
    unfold F B
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [norm_mul,norm_div,hN,Complex.norm_exp,rpow_def_of_pos hx]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [smoothCharacterLine_re,mul_comm a]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (exp_pos _).le ha hzl) (by positivity)
  have hμ : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (Icc (-T) T))
    infer_instance
  have hint_bnd (n : Nat.factoredNumbers (saddlePrimes y)) :
      (∫ t, ‖F n t‖ ∂μ) ≤ (B*μ.real univ)*((n.val:ℝ)^(-a)) := by
    calc
      _ ≤ ∫ _, B*((n.val:ℝ)^(-a)) ∂μ := integral_mono (hInt n).norm (integrable_const _) (hnorm n)
      _ = _ := by rw [integral_const,smul_eq_mul]; ring
  have hsumm : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) :=
    ((hasSum_friableRealZeta y ha).summable.mul_left (B*μ.real univ)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) hint_bnd
  have hseries := MeasureTheory.hasSum_integral_of_summable_integral_norm hInt hsumm
  have hsum (t : ℝ) :
      (∑' n, F n t) =
      Complex.exp (z t*(log x:ℂ))*smoothCharacterEuler y χ (z t)/z t := by
    have h := ((hasSum_smoothCharacterEuler y χ (hna t)).mul_left
      (Complex.exp (z t*(log x:ℂ))/z t)).tsum_eq
    convert h using 1
    · congr 1
      funext n
      unfold F A
      ring
    · ring
  have hF (n : Nat.factoredNumbers (saddlePrimes y)) (t : ℝ) :
      F n t = A n*(Complex.exp (z t*(log (x/(n.val:ℝ)):ℂ))/z t) := by
    unfold F smoothPerronGeo
    rw [log_div hx.ne' (hn₀ n).ne',Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add]
    have he : -(z t*(log (n.val:ℝ):ℂ)) = -z t*(log (n.val:ℝ):ℂ) := by ring
    rw [he]
    ring
  unfold smoothCharacterContour smoothPerronScalar
  change (2*(π:ℂ))⁻¹ *
      (∫ t, Complex.exp (z t*(log x:ℂ))*smoothCharacterEuler y χ (z t)/z t ∂μ) =
    ∑' n : Nat.factoredNumbers (saddlePrimes y), A n * ((2*(π:ℂ))⁻¹ *
      (∫ t, Complex.exp (z t*(log (x/(n.val:ℝ)):ℂ))/z t ∂μ))
  simp_rw [mul_left_comm (A _),← integral_const_mul, ← hF, ← hsum]
  simp_rw [integral_const_mul]
  rw [← hseries.tsum_eq]
  exact (hseries.summable.tsum_mul_left _).symm

end
end Patience.Sharp
