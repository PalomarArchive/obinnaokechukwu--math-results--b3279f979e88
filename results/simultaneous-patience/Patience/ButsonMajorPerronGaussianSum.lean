module
public import Patience.ButsonMajorPerronGaussian
public import Patience.ButsonMajorPerronContour

/-! # Actual friable Gaussian smoothing in Hildebrand–Tenenbaum Lemma 9 -/

@[expose] public section
namespace Patience.Sharp
open Real MeasureTheory
noncomputable section

/-- The exact source smooth weight on the positive friable integers. -/
def smoothPerronGaussianMass (x y Z : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers (saddlePrimes y), exp (-(Z*log (x/(n.val:ℝ)))^2/2)

private theorem gaussian_prefactor_pos {a Z : ℝ} (hZ : 0<Z) :
    0<√(2*π)*Z*exp (-a^2/(2*Z^2)) := by positivity

/-- The absolutely convergent termwise Gaussian transformation in HT
Lemma 9, at the actual finite friable Euler product. -/
theorem smoothPerronGaussianMass_transform {x a Z : ℝ} (hx : 0<x) (ha : 0<a)
    (hZ : 0<Z) (y : ℝ) :
    (∫ t : ℝ, Complex.exp ((-1/(2*(Z:ℂ)^2))*(t:ℂ)^2 +
      Complex.I*((a/Z^2:ℝ):ℂ)*(t:ℂ) + smoothPerronLine a t*(log x:ℂ)) *
        smoothPerronEuler y (smoothPerronLine a t)) =
    ((√(2*π)*Z*exp (-a^2/(2*Z^2)):ℝ):ℂ) * (smoothPerronGaussianMass x y Z:ℂ) := by
  let N := Nat.factoredNumbers (saddlePrimes y)
  let s := smoothPerronLine a
  let b : ℝ := 1/(2*Z^2)
  let D := √(2*π)*Z*exp (-a^2/(2*Z^2))
  let H (t : ℝ) := exp (-b*t^2)
  let B (t : ℝ) := Complex.exp ((-1/(2*(Z:ℂ)^2))*(t:ℂ)^2 +
    Complex.I*((a/Z^2:ℝ):ℂ)*(t:ℂ) + s t*(log x:ℂ))
  let F (n : N) (t : ℝ) := B t*smoothPerronGeo n.val (s t)
  let M (n : N) := exp (-(Z*log (x/(n.val:ℝ)))^2/2)
  have hD : 0<D := gaussian_prefactor_pos hZ
  have hn (n : N) : (0:ℝ)<n.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have hs (t : ℝ) : (s t).re=a := by simp [s,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hH : Integrable H := integrable_exp_neg_mul_sq (one_div_pos.mpr (by positivity))
  have hFcont (n : N) : Continuous (F n) := by unfold F B s smoothPerronLine smoothPerronGeo; fun_prop
  have hB (t : ℝ) : ‖B t‖ = H t*x^a := by
    unfold B H b
    have hZc : (Z:ℂ)≠0 := by exact_mod_cast hZ.ne'
    have hC : (-1/(2*(Z:ℂ)^2)) = ((-1/(2*Z^2):ℝ):ℂ) := by push_cast; ring
    rw [hC,Complex.norm_exp,rpow_def_of_pos hx,← exp_add]
    congr 1
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,
      add_zero]
    rw [hs,← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  have hNorm (n : N) (t : ℝ) : ‖F n t‖ = H t*(x^a*(n.val:ℝ)^(-a)) := by
    unfold F
    rw [norm_mul,hB]
    have hn' : ‖smoothPerronGeo n.val (s t)‖ = (n.val:ℝ)^(-a) := by
      rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos (hn n)]
      congr 1
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,hs]
      ring
    rw [hn',mul_assoc]
  have hInt (n : N) : Integrable (F n) :=
    (hH.mul_const _).mono' (hFcont n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => le_of_eq (hNorm n t))
  have hSumNorm : Summable (fun n => ∫ t, ‖F n t‖) := by
    have Hnorm (n : N) : (∫ t, ‖F n t‖) = ((∫ t, H t)*x^a)*(n.val:ℝ)^(-a) := by
      simp_rw [hNorm]
      rw [MeasureTheory.integral_mul_const]
      ring
    simp_rw [Hnorm]
    exact (hasSum_friableRealZeta y ha).summable.mul_left _
  have hSeries := hasSum_integral_of_summable_integral_norm hInt hSumNorm
  have ht (t : ℝ) : (∑' n, F n t) = B t*smoothPerronEuler y (s t) :=
    ((hasSum_smoothPerronEuler y (by rwa [hs])).mul_left _).tsum_eq
  have hTerm (n : N) : (∫ t, F n t) = (D:ℂ)*(M n:ℂ) := by
    let u := log (x/(n.val:ℝ))
    have hF' (t : ℝ) : F n t = Complex.exp ((-1/(2*(Z:ℂ)^2))*(t:ℂ)^2 +
        Complex.I*((u+a/Z^2:ℝ):ℂ)*(t:ℂ) + (a*u:ℝ)) := by
      unfold F B smoothPerronGeo s smoothPerronLine u
      rw [← Complex.exp_add,log_div hx.ne' (hn n).ne']
      congr 1
      push_cast
      ring
    simp_rw [hF']
    rw [smoothPerron_gaussian_laplace a u hZ]
    unfold D M u
    push_cast
    rw [sub_eq_add_neg,Complex.exp_add,neg_div]
    ring
  have hS : HasSum (fun n => (D:ℂ)*(M n:ℂ)) (∫ t, B t*smoothPerronEuler y (s t)) := by
    simp_rw [hTerm,ht] at hSeries
    exact hSeries
  have hSummable : Summable (fun n => (M n:ℂ)) :=
    (summable_mul_left_iff (show (D:ℂ)≠0 by exact_mod_cast hD.ne')).mp hS.summable
  change (∫ t, B t*smoothPerronEuler y (s t)) = (D:ℂ)*(↑(∑' n, M n):ℂ)
  rw [Complex.ofReal_tsum,← hSummable.tsum_mul_left]
  exact hS.tsum_eq.symm

end
end Patience.Sharp
