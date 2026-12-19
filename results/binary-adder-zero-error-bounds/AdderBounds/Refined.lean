module

public import AdderBounds.Witness

@[expose] public section

/-! # Sharper tangent, bracket for the scalar optimization -/

noncomputable section
open Real Set
namespace AdderBounds.Relax
open Spin
def tilt : ℝ := 239841/319841
def xi : ℝ := 2779/100000
def other : ℝ := 279841*xi/(40000*(1-xi)+279841*xi)
def mean : ℝ := (xi+other)/2
def point : ℝ := 1-2*mean

theorem inverse {d : ℝ} (hd : d ∈ Ioo 0 1) : fieldOf (L d / log 2) = d := by
  have h : 2 * (L d / log 2) * log 2 = log ((1+d)/(1-d)) := by
    rw [mul_assoc,div_mul_cancel₀ _ base_pos.ne',L,log_div (by linarith only [hd.1])
      (sub_pos.mpr hd.2).ne']
    ring
  have h₁ := sub_pos.mpr hd.2
  have h₂ : 0 < 1+d := by linarith only [hd.1]
  rw [fieldOf,h,exp_log (div_pos h₂ h₁),div_eq_iff (by positivity)]
  field_simp
  ring

theorem relaxation_cut {d u : ℝ} (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    scalar ≤ cut d u := by
  apply csSup_le ⟨_,witness⟩
  intro s hs
  let z := L d / log 2
  have hz := div_pos (L_pos hd) base_pos
  have he : z * log 2 = L d := div_mul_cancel₀ _ base_pos.ne'
  have hr : (2:ℝ)^z = exp (L d) := by rw [rpow_def_of_pos (by norm_num),←he,mul_comm]
  have h := mul_le_mul_of_nonneg_right (hs.2 z hz) base_pos.le
  rw [f,inverse hd,hr,logb,add_mul,sub_mul,div_mul_cancel₀ _ base_pos.ne',
    div_mul_cancel₀ _ base_pos.ne'] at h
  rw [cut, le_div_iff₀ (scale_pos hd hu),intercept,scaleFactor]
  linarith only [he,h,envelope_tangent hd hu (units hs.1)]

theorem tilt_ok : tilt ∈ Ioo (0:ℝ) 1 := by norm_num [tilt]
theorem point_ok : point ∈ Ioo (0:ℝ) 1 := by norm_num [point,mean,other,xi]

theorem calibrated : L tilt = log (529/200) ∧ c tilt point 0 = other-xi := by
  constructor
  · rw [L,← log_div (by norm_num [tilt]) (by norm_num [tilt]),
      show (1+tilt)/(1-tilt) = (529/200:ℝ)^2 by norm_num [tilt],log_pow]
    norm_num
  · have h : D tilt point 0 = 1-tilt*(other-xi) := by
      rw [D,show 1-tilt^2 + tilt^2*(point^2+0^2) - 2*tilt*point*0 =
        (1-tilt*(other-xi))^2 by norm_num [tilt,point,mean,other,xi],
        sqrt_sq (by norm_num [tilt,other,xi])]
    rw [c,h]
    norm_num [tilt,point,mean,other,xi]

private theorem log_r : 0.97267106531025 < log (529/200) ∧ log (529/200) < 0.97267106531027 := by
  have h := shifted (x:=(529/200)) (n:=529) (m:=400) (r:=27952388475031739468) (j:=-1)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_Z : 1.53579137226579 < log (929/200) ∧ log (929/200) < 1.53579137226581 := by
  have h := shifted (x:=(929/200)) (n:=929) (m:=800) (r:=14949701114591122095) (j:=-2)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_xi : -3.58307903522773 < log xi ∧ log xi < -3.58307903522771 := by
  have h := shifted (x:=xi) (n:=5558) (m:=3125) (r:=57580404813194715451) (j:=6)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_xi : -0.02818344847429 < log (1-xi) ∧ log (1-xi) < -0.02818344847427 := by
  have h := shifted (x:=(1-xi)) (n:=97221) (m:=50000) (r:=66496373208565648840) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_other : -1.79185575657082 < log other ∧ log other < -1.7918557565708 := by
  have h := shifted (x:=other) (n:=270496744) (m:=202892093) (r:=28758578510902226591) (j:=3)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_other : -0.18230230043791 < log (1-other) ∧ log (1-other) < -0.18230230043789 := by
  have h := shifted (x:=(1-other)) (n:=338160000) (m:=202892093) (r:=51084488012204211969) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_mean : -2.33077564104618 < log mean ∧ log mean < -2.33077564104616 := by
  have h := shifted (x:=mean) (n:=3945046426447) (m:=2536151162500) (r:=44181308119360933856) (j:=4)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

private theorem log_comp_mean : -0.10227673071892 < log (1-mean) ∧ log (1-mean) < -0.1022767307189 := by
  have h := shifted (x:=(1-mean)) (n:=36633372173553) (m:=20289209300000) (r:=59087044984103233374) (j:=1)
    (by norm_num [xi,other,mean]) (by norm_num [xi,other,mean]) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num [Precise.scale] at h
  constructor <;> linarith only [h.1,h.2,Scalar.log_two.1,Scalar.log_two.2]

theorem logit (p : ℝ) (h : p ≠ 0) (h' : 1-p ≠ 0) :
    L (1-2*p) = (log (1-p)-log p)/2 := by
  rw [L,show 1+(1-2*p)=2*(1-p) by ring,show 1-(1-2*p)=2*p by ring,
    log_mul (by norm_num) h',log_mul (by norm_num) h]
  ring

theorem entropy (p : ℝ) : E (1-2*p) = -p*log p-(1-p)*log (1-p) := by
  rw [at_mean,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  ring

private theorem sum_spin : point+c tilt point 0 = 1-2*xi := by
  rw [calibrated.2,point,mean]
  ring

private theorem diff_spin : point-c tilt point 0 = 1-2*other := by
  rw [calibrated.2,point,mean]
  ring

private theorem slope : 0.15872819568 < line tilt point := by
  rw [line,lt_sub_iff_add_lt,lt_div_iff₀ (L_pos point_ok),
    W,sum_spin,diff_spin,point,logit xi (by norm_num [xi]) (by norm_num [xi]),
    logit other (by norm_num [other,xi]) (by norm_num [other,xi]),
    logit mean (by norm_num [mean,other,xi]) (by norm_num [mean,other,xi])]
  linarith only [log_xi.2,log_other.2,log_mean.1,log_comp_xi.1,log_comp_other.1,log_comp_mean.2]

private theorem E_limit : E point < 0.318932085113 := by
  rw [point,entropy]
  have h := log_mean
  have h' := log_comp_mean
  unfold mean other xi at *
  linarith only [h.1,h'.1]

private theorem gain_limit : 0.03735545722 < gain tilt point 0 := by
  rw [boundary,sum_spin,diff_spin,entropy,entropy,calibrated.1,calibrated.2]
  have h := E_limit
  have hx := log_xi
  have hx' := log_comp_xi
  have hb := log_other
  have hb' := log_comp_other
  unfold other xi at *
  linarith only [h,hx.2,hx'.2,hb.2,hb'.2,log_r.1]

theorem refined : cut tilt point < 1.460148030 := by
  have hq : E point + (1-1.460148030)*log 2 ≤ 0 := by linarith only [E_limit,Scalar.log_two.1]
  have h₁ := mul_le_mul_of_nonpos_right slope.le hq
  rw [cut,div_lt_iff₀ (scale_pos tilt_ok point_ok),intercept,scaleFactor,calibrated.1,
    exp_log (by norm_num : (0:ℝ)<529/200),show (2:ℝ)+529/200=929/200 by norm_num]
  linarith only [h₁,E_limit,Scalar.log_two.1,log_r.1,log_Z.2,gain_limit]

theorem bracket : 1.460148 < scalar ∧ scalar < 1.460148030 :=
  ⟨lower,(relaxation_cut tilt_ok point_ok).trans_lt refined⟩

end AdderBounds.Relax
