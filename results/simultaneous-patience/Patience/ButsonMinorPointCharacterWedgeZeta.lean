module
public import Patience.ButsonMinorPointCharacterWedgeMellin

/-! # Regularized zeta near the line one

Montgomery–Vaughan §6.1 and Lemma 11.1 principal case; the actual
regularization uses subtracting the continuous reference count from
the floor in ordinary Mellin summation.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Finset MeasureTheory Real Set
open scoped Topology
noncomputable section

def boundedMellinKernel (P : ℝ → ℂ) (s : ℂ) (t : ℝ) : ℂ :=
  P t*Complex.exp (-((s+1)*(Real.log t:ℂ)))

private theorem boundedMellinKernel_exp_norm {t : ℝ} (ht : 0<t) (s : ℂ) :
    ‖Complex.exp (-((s+1)*(Real.log t:ℂ)))‖=t^(-(s.re+1)) := by
  rw [Complex.norm_exp,rpow_def_of_pos ht]
  congr 1
  simp only [Complex.neg_re,Complex.mul_re,Complex.add_re,Complex.one_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

private theorem boundedMellinKernel_measurable {P : ℝ → ℂ} (hP : Measurable P) (s : ℂ) :
    Measurable (boundedMellinKernel P s) := by
  unfold boundedMellinKernel
  exact hP.mul (by fun_prop)

private theorem boundedMellinKernel_norm_le {P : ℝ → ℂ} {C : ℝ}
    (hPC : ∀ t>1, ‖P t‖≤C) {s : ℂ} {t : ℝ} (ht : 1<t) :
    ‖boundedMellinKernel P s t‖≤C*t^(-(s.re+1)) := by
  unfold boundedMellinKernel
  rw [norm_mul,boundedMellinKernel_exp_norm (by linarith)]
  exact mul_le_mul_of_nonneg_right (hPC t ht)
    (rpow_nonneg (by linarith) _)

private theorem boundedMellinKernel_integrable {P : ℝ → ℂ} {C : ℝ}
    (hP : Measurable P) (hPC : ∀ t>1, ‖P t‖≤C) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (boundedMellinKernel P s) (Ioi (1:ℝ)) := by
  have hpow := integrableOn_Ioi_rpow_of_lt
    (show -(s.re+1)< -1 by linarith) (show (0:ℝ)<1 by norm_num)
  refine (hpow.const_mul C).mono' (boundedMellinKernel_measurable hP s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact boundedMellinKernel_norm_le hPC (mem_Ioi.mp ht)

private theorem boundedMellinIntegral_differentiableAt {P : ℝ → ℂ} {C : ℝ}
    (hP : Measurable P) (hC : 0≤C) (hPC : ∀ t>1, ‖P t‖≤C) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (fun z => ∫ t in Ioi (1:ℝ), boundedMellinKernel P z t) s := by
  let μ : Measure ℝ := volume.restrict (Ioi 1)
  let e := s.re/4
  let U := {z : ℂ | 2*e<z.re}
  let G (z : ℂ) (t : ℝ) := (- (Real.log t:ℂ))*boundedMellinKernel P z t
  let B (t : ℝ) := (C/e)*t^(-1-e)
  have he : 0<e := by unfold e; positivity
  have hU : U∈𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 2*e<s.re by unfold e; linarith)
  have hB : Integrable B μ :=
    (integrableOn_Ioi_rpow_of_lt (show -1-e< -1 by linarith)
      (show (0:ℝ)<1 by norm_num)).const_mul _
  have hGm : AEStronglyMeasurable (G s) μ := by
    unfold G
    exact ((show Measurable (fun t : ℝ => -(Real.log t:ℂ)) by fun_prop).mul
      (boundedMellinKernel_measurable hP s)).aestronglyMeasurable
  have hGd (t : ℝ) (z : ℂ) :
      HasDerivAt (fun z => boundedMellinKernel P z t) (G z t) z := by
    have hl : HasDerivAt (fun z : ℂ => -((z+1)*(Real.log t:ℂ))) (-(Real.log t:ℂ)) z := by
      have h := (((hasDerivAt_id z).add_const 1).mul_const (Real.log t:ℂ)).neg
      simp only [id_eq,one_mul] at h
      convert h using 1
    have hh := hl.cexp.const_mul (P t)
    change HasDerivAt (fun z => P t*cexp (-((z+1)*(Real.log t:ℂ)))) (G z t) z
    convert hh using 1
    unfold G boundedMellinKernel
    ring
  have hGb : ∀ᵐ t ∂μ, ∀ z∈U, ‖G z t‖≤B t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht z hz
    have ht₁ : 1<t := mem_Ioi.mp ht
    have h0 : 0<t := by linarith
    have hz' : 2*e<z.re := hz
    have hlog : 0≤Real.log t := log_nonneg ht₁.le
    unfold G
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    calc
      _ ≤ (t^e/e)*(C*t^(-(z.re+1))) :=
        mul_le_mul (log_le_rpow_div h0.le he) (boundedMellinKernel_norm_le hPC ht₁)
          (norm_nonneg _) (by positivity)
      _ = (C/e)*t^(e-(z.re+1)) := by
        rw [sub_eq_add_neg,rpow_add h0]
        ring
      _ ≤ B t := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le ht₁.le (by linarith)) (by positivity)
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=boundedMellinKernel P)
    hU (Filter.Eventually.of_forall fun z => (boundedMellinKernel_measurable hP z).aestronglyMeasurable)
    (boundedMellinKernel_integrable hP hPC hs) hGm hGb hB
    (Filter.Eventually.of_forall fun t z _ => hGd t z)).2
  exact hDiff.differentiableAt

def zetaFloorRemainder (t : ℝ) : ℂ := ((⌊t⌋₊:ℕ):ℂ)-(t:ℂ)

private theorem zetaFloorRemainder_measurable : Measurable zetaFloorRemainder := by
  unfold zetaFloorRemainder
  exact ((measurable_of_countable (fun n : ℕ => (n:ℂ))).comp Nat.measurable_floor).sub
    (by fun_prop)

private theorem zetaFloorRemainder_bound (t : ℝ) (ht : 1<t) :
    ‖zetaFloorRemainder t‖≤1 := by
  unfold zetaFloorRemainder
  rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by linarith : 0≤t)))]
  have h := Nat.lt_floor_add_one t
  linarith

/-- Ordinary Riemann zeta with its pole removed in the right half-plane. -/
def smoothWedgeZetaRegular (s : ℂ) : ℂ :=
  s+s*(s-1)*(∫ t in Ioi (1:ℝ), boundedMellinKernel zetaFloorRemainder s t)

/-- The pole-removed zeta function is actually holomorphic on the
whole right half-plane, including s=1. -/
theorem smoothWedgeZetaRegular_differentiableAt {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ smoothWedgeZetaRegular s := by
  unfold smoothWedgeZetaRegular
  exact differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const _)).mul
    (boundedMellinIntegral_differentiableAt zetaFloorRemainder_measurable zero_le_one
      zetaFloorRemainder_bound hs))

private theorem zetaMellin_pureIntegral {s : ℂ} (hs : 1<s.re) :
    (∫ t in Ioi (1:ℝ), (t:ℂ)^(-s)) = (s-1)⁻¹ := by
  have hs' : (-s).re < -1 := by simpa using neg_lt_neg hs
  rw [integral_Ioi_cpow_of_lt hs' (show (0:ℝ)<1 by norm_num)]
  norm_num
  have hn : s-1≠0 := by
    intro h
    have hh := sub_eq_zero.mp h
    simp [hh] at hs
  have hn' : -s+1≠0 := by rwa [show -s+1= -(s-1) by ring,neg_ne_zero]
  field_simp [hn,hn']
  ring

/-- On the original half-plane where the Dirichlet series converges
absolutely the regularization is literally (s−1)ζ(s). -/
theorem smoothWedgeZetaRegular_eq {s : ℂ} (hs : 1<s.re) :
    smoothWedgeZetaRegular s=(s-1)*riemannZeta s := by
  let P (t : ℝ) := boundedMellinKernel zetaFloorRemainder s t
  let Q (t : ℝ) : ℂ := (t:ℂ)^(-s)
  have hS : (s-1)≠0 := by intro h; have he := sub_eq_zero.mp h; simp [he] at hs
  have hO : (fun n : ℕ => ∑ _ ∈ Icc 1 n,(1:ℂ))=O[atTop]
      (fun n => (n:ℝ)^(1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    simp
  have hseries := LSeries_eq_mul_integral (fun _ => (1:ℂ))
    (by norm_num : (0:ℝ)≤1) hs (LSeriesSummable_one_iff.mpr hs) hO
  change LSeries 1 s=_ at hseries
  rw [LSeries_one_eq_riemannZeta hs] at hseries
  have heq : (∫ t in Ioi (1:ℝ), (∑ _ ∈ Icc 1 ⌊t⌋₊,(1:ℂ))*(t:ℂ)^(-(s+1))) =
      ∫ t in Ioi (1:ℝ),P t+Q t := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    dsimp only
    have ht0 : 0<t := by linarith [mem_Ioi.mp ht]
    have htC : (t:ℂ)≠0 := by exact_mod_cast ht0.ne'
    have hExp : Complex.exp (-((s+1)*(Real.log t:ℂ)))=(t:ℂ)^(-(s+1)) := by
      rw [Complex.cpow_def_of_ne_zero htC,← Complex.ofReal_log ht0.le]
      congr 1
      ring
    have hExp' : (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s) := by
      calc
        _ = (t:ℂ)^(1:ℂ)*(t:ℂ)^(-(s+1)) := by rw [Complex.cpow_one]
        _ = (t:ℂ)^(1+(-(s+1))) := (Complex.cpow_add _ _ htC).symm
        _ = _ := by congr 1; ring
    unfold P Q boundedMellinKernel zetaFloorRemainder
    rw [hExp,← hExp']
    have hcard : (∑ _ ∈ Icc 1 ⌊t⌋₊,(1:ℂ))=(⌊t⌋₊:ℂ) := by simp
    rw [hcard]
    ring
  have hP : IntegrableOn P (Ioi (1:ℝ)) :=
    boundedMellinKernel_integrable zetaFloorRemainder_measurable zetaFloorRemainder_bound
      (by linarith)
  have hQ : IntegrableOn Q (Ioi (1:ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) (by norm_num : (0:ℝ)<1)
  rw [heq,integral_add hP hQ,zetaMellin_pureIntegral hs] at hseries
  unfold smoothWedgeZetaRegular
  change s+s*(s-1)*(∫ t in Ioi (1:ℝ),P t) = _
  rw [hseries]
  field_simp
  ring

/-- Uniform polynomial growth on fixed right-half-plane disks for the
actual regularized zeta function. -/
theorem smoothWedgeZetaRegular_norm_le {s : ℂ} (hs : 0<s.re) :
    ‖smoothWedgeZetaRegular s‖≤‖s‖+‖s‖*‖s-1‖/s.re := by
  unfold smoothWedgeZetaRegular
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hf : IntegrableOn (boundedMellinKernel zetaFloorRemainder s) (Ioi (1:ℝ)) :=
    boundedMellinKernel_integrable zetaFloorRemainder_measurable zetaFloorRemainder_bound hs
  have hpow := integrableOn_Ioi_rpow_of_lt (show -(s.re+1)< -1 by linarith)
    (show (0:ℝ)<1 by norm_num)
  have hDom (t : ℝ) (ht : t∈Ioi (1:ℝ)) :
      ‖boundedMellinKernel zetaFloorRemainder s t‖≤ t^(-(s.re+1)) := by
    simpa only [one_mul] using boundedMellinKernel_norm_le zetaFloorRemainder_bound (s:=s) ht
  have hi : ‖∫ t in Ioi (1:ℝ),boundedMellinKernel zetaFloorRemainder s t‖≤1/s.re := by
    calc
      _ ≤ ∫ t in Ioi (1:ℝ),‖boundedMellinKernel zetaFloorRemainder s t‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (1:ℝ), t^(-(s.re+1)) :=
        setIntegral_mono_on hf.norm hpow measurableSet_Ioi hDom
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (show -(s.re+1)< -1 by linarith)
          (show (0:ℝ)<1 by norm_num),one_rpow]
        rw [show -(s.re+1)+1= -s.re by ring]
        ring
  rw [div_eq_mul_inv]
  gcongr
  simpa only [one_div] using hi

end
end Patience.Sharp
