module
public import Patience.ButsonMajorPerronCubicBound
public import Patience.ButsonMajorPerronContour

/-! # Comparing the actual signed saddle kernel to its centered Gaussian -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- The exponential is Lipschitz on a common real-part sublevel,
with the natural exponential factor rather than an absolute bound
on the imaginary displacement. -/
theorem smoothPerron_complexExp_sub_le {z w : ℂ} {R : ℝ}
    (hz : z.re≤R) (hw : w.re≤R) :
    ‖Complex.exp z-Complex.exp w‖≤exp R*‖z-w‖ := by
  let f (t : ℝ) := Complex.exp (w+(t:ℂ)*(z-w))
  let f' (t : ℝ) := f t*(z-w)
  have hDer (t : ℝ) : HasDerivAt f (f' t) t := by
    have hT : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (((hT.mul_const (z-w)).const_add w).cexp) using 1
    simp [f',f]
  have hB (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖f' t‖≤exp R*‖z-w‖ := by
    unfold f' f
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (norm_nonneg _)
    rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.sub_re]
    nlinarith only [mul_le_mul_of_nonneg_left hz ht.1,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht.2)]
  have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=f) (f':=f') (fun t _ => (hDer t).hasDerivWithinAt)
    (fun t ht => hB t (Set.Ico_subset_Icc_self ht))
  simpa only [f,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,
    add_sub_cancel] using H

/-- Unstandardized signed central kernel, normalized by its
positive value at the saddle. -/
def smoothPerronSignedKernel (x y τ : ℝ) : ℂ :=
  let a := smoothSaddle x y
  let z := smoothPerronLine a τ
  Complex.exp (smoothPerronPhase x y z-smoothPerronPhase x y (a:ℂ))*
    ((a:ℂ)/z)

theorem smoothPerronSignedKernel_eq_euler {x y τ : ℝ} (hx : 0<x)
    (ha : 0<smoothSaddle x y) :
    let a := smoothSaddle x y
    let z := smoothPerronLine a τ
    smoothPerronSignedKernel x y τ =
      ((a:ℂ)/((x^a*friableRealZeta y a:ℝ):ℂ))*
        (Complex.exp (z*(log x:ℂ))*smoothPerronEuler y z/z) := by
  dsimp only
  let a := smoothSaddle x y
  let z := smoothPerronLine a τ
  have hz : 0<z.re := by simpa [z,smoothPerronLine,Complex.add_re,Complex.mul_re] using ha
  have ha' : 0<(a:ℂ).re := by simpa only [Complex.ofReal_re]
  change Complex.exp (smoothPerronPhase x y z-smoothPerronPhase x y (a:ℂ))*((a:ℂ)/z)=_
  rw [Complex.exp_sub,smoothPerronPhase_exp x y hz,smoothPerronPhase_exp x y ha',
    smoothPerronEuler_ofReal,← Complex.ofReal_mul,← Complex.ofReal_exp,
    mul_comm a,← rpow_def_of_pos hx,← Complex.ofReal_mul]
  ring

private theorem signedKernel_exp_phase_bound {x y b τ : ℝ} (hx : 0<x)
    (hb : 0<b) (ha : b≤smoothSaddle x y) (hy : 2≤y) (hτ : |τ| * log y≤1) :
    let a := smoothSaddle x y
    let V := smoothPerronRealVariance y a
    let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
    ‖Complex.exp (smoothPerronPhase x y (smoothPerronLine a τ)-
       smoothPerronPhase x y (a:ℂ))‖≤exp (-c*V*τ^2) := by
  dsimp only
  let a := smoothSaddle x y
  let z := smoothPerronLine a τ
  have ha₀ := hb.trans_le ha
  have hzR : z.re=a := by simp [z,smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hz : 0<z.re := by rwa [hzR]
  have he : ‖Complex.exp (z*(log x:ℂ))‖=x^a := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,hzR,mul_comm,← rpow_def_of_pos hx]
  have he₀ : ‖Complex.exp ((a:ℂ)*(log x:ℂ))‖=x^a := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),mul_comm,← rpow_def_of_pos hx]
  change ‖Complex.exp (smoothPerronPhase x y z-smoothPerronPhase x y (a:ℂ))‖≤_
  rw [Complex.exp_sub,norm_div,smoothPerronPhase_exp x y hz,
    smoothPerronPhase_exp x y (show 0<(a:ℂ).re by simpa only [Complex.ofReal_re]),
    smoothPerronEuler_ofReal,norm_mul,norm_mul,he,he₀,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (friableRealZeta_pos y ha₀),mul_div_mul_left _ _ (rpow_pos_of_pos hx _).ne']
  refine (div_le_iff₀ (friableRealZeta_pos y ha₀)).mpr ?_
  have H := smoothPerronEuler_central_damping hb ha hy hτ
  refine H.trans_eq ?_
  rw [mul_comm]
  congr 2
  ring

/-- On the entire published central segment, the signed kernel and
its Gaussian both have a common Gaussian envelope; their difference
charges the genuine cubic and quartic phase errors and reciprocal
linear error. -/
theorem smoothPerronSignedKernel_gaussian_error {x y b : ℝ}
    (hx : 1<x) (hy : 2≤y) (hb : 0<b) (ha : b≤smoothSaddle x y) (τ : ℝ)
    (hτ : |τ| * log y≤1) :
    let a := smoothSaddle x y
    let V := smoothPerronRealVariance y a
    let d := 1-(2:ℝ)^(-b)
    let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
    ‖smoothPerronSignedKernel x y τ‖≤exp (-c*V*τ^2) ∧
    ‖smoothPerronSignedKernel x y τ-((exp (-(V*τ^2/2)):ℝ):ℂ)‖≤
      exp (-c*V*τ^2)*((2/d)*(log y)*V*|τ|^3/6+
        ((6/d^2)*(log y)^2*V)*|τ|^4/6+|τ|/b) := by
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let d := 1-(2:ℝ)^(-b)
  let c₁ := 2/π^2/(1+d⁻¹^2)
  let c := min c₁ (1/2)
  let z := smoothPerronLine a τ
  let q := (a:ℂ)/z
  let P := smoothPerronPhase x y z-smoothPerronPhase x y (a:ℂ)
  let G := -((V*τ^2/2:ℝ):ℂ)
  let E := exp (-c*V*τ^2)
  have ha₀ : 0<a := hb.trans_le ha
  have hV : 0≤V := by unfold V smoothPerronRealVariance; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hz : a≤‖z‖ := by
    simpa [z,smoothPerronLine,Complex.add_re,Complex.mul_re] using Complex.re_le_norm z
  have hz₀ : z≠0 := norm_pos_iff.mp (ha₀.trans_le hz)
  have hqn : ‖q‖≤1 := by
    unfold q
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha₀]
    exact (div_le_one (ha₀.trans_le hz)).mpr hz
  have hqsub : ‖q-1‖≤|τ|/b := by
    unfold q
    rw [div_sub_one hz₀,norm_div,show (a:ℂ)-z= -((τ:ℝ):ℂ)*Complex.I by unfold z smoothPerronLine; ring,
      norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hb (ha.trans hz)
  have hP₀ := signedKernel_exp_phase_bound (zero_lt_one.trans hx) hb ha hy hτ
  have hVτ : 0≤V*τ^2 := mul_nonneg hV (sq_nonneg τ)
  have hP : ‖Complex.exp P‖≤E := by
    refine hP₀.trans (exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right (min_le_left c₁ (1/2)) hVτ
    change -c₁*V*τ^2≤ -c*V*τ^2
    nlinarith only [h]
  have hG : ‖Complex.exp G‖≤E := by
    unfold G E
    rw [Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right c₁ (1/2)) hVτ
    nlinarith only [h]
  have hPG : ‖Complex.exp P-Complex.exp G‖≤E*‖P-G‖ := by
    rw [Complex.norm_exp,exp_le_exp] at hP hG
    exact smoothPerron_complexExp_sub_le hP hG
  have hTaylor := smoothPerronPhase_saddle_quadratic hx hy hb ha τ
  have hT : ‖P-G‖≤(2/d)*(log y)*V*|τ|^3/6+((6/d^2)*(log y)^2*V)*|τ|^4/6 := by
    refine (le_of_eq ?_).trans hTaylor
    congr 1
    unfold P G z smoothPerronLine
    push_cast
    ring
  have hGexp : Complex.exp G = ((exp (-(V*τ^2/2)):ℝ):ℂ) := by
    unfold G
    rw [Complex.ofReal_exp,Complex.ofReal_neg]
  change ‖Complex.exp P*q‖≤E ∧ ‖Complex.exp P*q-((exp (-(V*τ^2/2)):ℝ):ℂ)‖≤_
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hqn).trans hP
  · rw [← hGexp,show Complex.exp P*q-Complex.exp G =
      (Complex.exp P-Complex.exp G)*q+Complex.exp G*(q-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖Complex.exp P-Complex.exp G‖+E*(|τ|/b) :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) hqn)
          (mul_le_mul hG hqsub (norm_nonneg _) (exp_pos _).le)
      _ ≤ E*‖P-G‖+E*(|τ|/b) := add_le_add_left hPG _
      _ ≤ _ := (add_le_add_left (mul_le_mul_of_nonneg_left hT (exp_pos _).le) _).trans_eq (by ring)

end
end Patience.Sharp
