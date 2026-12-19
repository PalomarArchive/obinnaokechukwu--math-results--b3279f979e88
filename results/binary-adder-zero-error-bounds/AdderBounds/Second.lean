module

public import AdderBounds.Refined

@[expose] public section

/-! # Second tangent at ξ=0.0206 and strict intercept comparison -/

noncomputable section
open Real Set
namespace AdderBounds.Residual
open Spin Scalar
def k : ℝ := 0.423
namespace Second
def xi : ℝ := 206/10000
def other : ℝ := 2809*xi/(400*(1-xi)+2809*xi)
def mean : ℝ := (xi+other)/2
def atPoint : ℝ := 1-2*mean

theorem ok : atPoint ∈ Ioo (0:ℝ) 1 := by norm_num [atPoint,mean,other,xi]

theorem calibration : c field atPoint 0 = other-xi := by
  have h : D field atPoint 0 = 1-field*(other-xi) := by
    rw [D,show 1-field^2 + field^2*(atPoint^2+0^2) - 2*field*atPoint*0 =
      (1-field*(other-xi))^2 by norm_num [field,atPoint,mean,other,xi],
      sqrt_sq (by norm_num [field,other,xi])]
  rw [c,h]
  norm_num [field,atPoint,mean,other,xi]

private theorem log_xi : -3.88246420318661 < log xi ∧ log xi < -3.88246420318659 := by
  have h := Relax.shifted (x:=xi) (n:=824) (m:=625) (r:=27641888017307020057) (j:=6)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_xi : -0.02081513971393 < log (1-xi) ∧ log (1-xi) < -0.02081513971391 := by
  have h := Relax.shifted (x:=(1-xi)) (n:=4897) (m:=2500) (r:=67233204084602525676) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_other : -2.050295167728 < log other ∧ log other < -2.05029516772798 := by
  have h := Relax.shifted (x:=other) (n:=2314616) (m:=2248127) (r:=2914637395183822539) (j:=3)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_other : -0.13776538425158 < log (1-other) ∧ log (1-other) < -0.13776538425156 := by
  have h := Relax.shifted (x:=(1-other)) (n:=3917600) (m:=2248127) (r:=55538179630836752839) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_mean : -2.59496544639523 < log mean ∧ log mean < -2.59496544639521 := by
  have h := Relax.shifted (x:=mean) (n:=1678192081) (m:=1405079375) (r:=17762327584455541653) (j:=4)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_mean : -0.07758156545688 < log (1-mean) ∧ log (1-mean) < -0.07758156545686 := by
  have h := Relax.shifted (x:=(1-mean)) (n:=20803077919) (m:=11240635000) (r:=61556561510307108088) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem sum_spin : atPoint+c field atPoint 0 = 1-2*xi := by
  rw [calibration,atPoint,mean]; ring

private theorem diff_spin : atPoint-c field atPoint 0 = 1-2*other := by
  rw [calibration,atPoint,mean]; ring

private theorem slope : 0.146861 < line field atPoint ∧ line field atPoint < 0.146862 := by
  rw [line,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (L_pos ok),
    div_lt_iff₀ (L_pos ok),W,sum_spin,diff_spin,atPoint,
    Relax.logit xi (by norm_num [xi]) (by norm_num [xi]),
    Relax.logit other (by norm_num [other,xi]) (by norm_num [other,xi]),
    Relax.logit mean (by norm_num [mean,other,xi]) (by norm_num [mean,other,xi])]
  constructor <;> linarith only [log_xi.1,log_xi.2,log_other.1,log_other.2,log_mean.1,log_mean.2,
    log_comp_xi.1,log_comp_xi.2,log_comp_other.1,log_comp_other.2,log_comp_mean.1,log_comp_mean.2]

private theorem E_limit : E atPoint < 0.2655004 := by
  rw [atPoint,Relax.entropy]
  have h := log_mean
  have h' := log_comp_mean
  unfold mean other xi at *
  linarith only [h.1,h'.1]

private theorem gain_limit : 0.0293066 < gain field atPoint 0 := by
  rw [boundary,sum_spin,diff_spin,Relax.entropy,Relax.entropy,calibrated.1,calibration]
  have h := E_limit
  have hx := log_xi
  have hx' := log_comp_xi
  have hb := log_other
  have hb' := log_comp_other
  unfold other xi at *
  linarith only [h,hx.2,hx'.2,hb.2,hb'.2,log_ratio.1]

theorem slopes : 0 < line field atPoint ∧ line field atPoint + 0.013 < line field atSpin ∧
    line field atSpin < 0.16 := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [slope.1,slope.2,slope_tight.1,slope_tight.2]

theorem change :
    (scaleFactor field atSpin - scaleFactor field atPoint)*(1+k) <
      intercept field atPoint - intercept field atSpin := by
  have h₀ : 0 ≤ E atSpin-0.423*log 2 := by linarith only [E_bounds.1,log_two.2]
  have h₁ : E atPoint-0.423*log 2 ≤ 0 := by linarith only [E_limit,log_two.1]
  have e₀ := mul_le_mul_of_nonneg_right slope_tight.1.le h₀
  have e₁ := mul_le_mul_of_nonpos_right slope.1.le h₁
  unfold intercept scaleFactor k
  linarith only [e₀,e₁,E_bounds.1,E_limit,log_two.2,gain_limit,gain_bounds.2]
end Second
end AdderBounds.Residual
