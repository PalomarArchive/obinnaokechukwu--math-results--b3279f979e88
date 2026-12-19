module

public import AdderBounds.ScalarLogs

@[expose] public section

/-! # The strict two-sender converse
The entire argument applies to the supremum, not only to attained rates.
-/
noncomputable section
open Real Set
namespace AdderBounds
namespace Scalar
open Spin

theorem field_ok : field ∈ Ioo (0:ℝ) 1 := by norm_num [field]
theorem point_ok : atSpin ∈ Ioo (0:ℝ) 1 := by norm_num [atSpin,q,b,xi]

theorem calibrated : L field = log (53/20) ∧ c field atSpin 0 = b-xi := by
  constructor
  · rw [L,← log_div (by norm_num [field]) (by norm_num [field]),
      show (1+field)/(1-field) = (53/20:ℝ)^2 by norm_num [field],log_pow]
    norm_num
  · have h : D field atSpin 0 = 1-field*(b-xi) := by
      rw [D,show 1-field^2 + field^2*(atSpin^2+0^2) - 2*field*atSpin*0 =
        (1-field*(b-xi))^2 by norm_num [field,atSpin,q,b,xi],
        sqrt_sq (by norm_num [field,b,xi])]
    rw [c,h]
    norm_num [field,atSpin,q,b,xi]

private theorem logit (p : ℝ) (h : p ≠ 0) (h' : 1-p ≠ 0) :
    L (1-2*p) = (log (1-p)-log p)/2 := by
  rw [L,show 1+(1-2*p)=2*(1-p) by ring,show 1-(1-2*p)=2*p by ring,
    log_mul (by norm_num) h',log_mul (by norm_num) h]
  ring

private theorem entropy (p : ℝ) : E (1-2*p) = -p*log p-(1-p)*log (1-p) := by
  rw [E,show (1-(1-2*p))/2=p by ring,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  ring

private theorem sum_spin : atSpin+c field atSpin 0 = 1-2*xi := by
  rw [calibrated.2,atSpin,q]
  ring

private theorem diff_spin : atSpin-c field atSpin 0 = 1-2*b := by
  rw [calibrated.2,atSpin,q]
  ring

theorem slope_tight : 0.15992569682614 < line field atSpin ∧
    line field atSpin < 0.15992569682615 := by
  rw [line,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ (L_pos point_ok),
    div_lt_iff₀ (L_pos point_ok),W,sum_spin,diff_spin,atSpin,
    logit xi (by norm_num [xi]) (by norm_num [xi]),
    logit b (by norm_num [b,xi]) (by norm_num [b,xi]),
    logit q (by norm_num [q,b,xi]) (by norm_num [q,b,xi])]
  constructor <;> linarith only [log_xi.1,log_xi.2,log_b.1,log_b.2,log_q.1,log_q.2,
    log_one_xi.1,log_one_xi.2,log_one_b.1,log_one_b.2,log_one_q.1,log_one_q.2]

theorem slope_bounds : 0.15992569682 < line field atSpin ∧
    line field atSpin < 0.15992569683 := by
  constructor <;> linarith only [slope_tight.1,slope_tight.2]

theorem E_bounds : 0.321631520843359 < E atSpin ∧ E atSpin < 0.321631520843360 := by
  rw [atSpin,entropy]
  have h := log_q
  have h' := log_one_q
  unfold q b xi at *
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

theorem gain_bounds : 0.037917526818292 < gain field atSpin 0 ∧
    gain field atSpin 0 < 0.037917526818294 := by
  rw [boundary,sum_spin,diff_spin,entropy,entropy,calibrated.1,calibrated.2]
  have h := E_bounds
  have hx := log_xi
  have hx' := log_one_xi
  have hb := log_b
  have hb' := log_one_b
  unfold b xi at *
  constructor <;> linarith only [h.1,h.2,hx.1,hx.2,hx'.1,hx'.2,hb.1,hb.2,hb'.1,hb'.2,
    log_ratio.1,log_ratio.2]

theorem rate_bounds : 1.4601494941284 < cut field atSpin ∧
    cut field atSpin < 1.4601494941285 := by
  have hp : 0 ≤ E atSpin + (1-1.4601494941284) * log 2 := by linarith only [E_bounds.1,log_two.2]
  have hq : 0 ≤ E atSpin + (1-1.4601494941285) * log 2 := by linarith only [E_bounds.1,log_two.2]
  have h₁ := mul_le_mul_of_nonneg_right slope_tight.1.le hp
  have h₂ := mul_le_mul_of_nonneg_right slope_tight.2.le hq
  have h := scale_pos field_ok point_ok
  rw [cut,lt_div_iff₀ h,div_lt_iff₀ h,intercept,scaleFactor,calibrated.1,
    exp_log (by norm_num : (0:ℝ)<53/20),show (2:ℝ)+53/20=93/20 by norm_num]
  constructor
  · linarith only [h₁,E_bounds.1,log_two.2,log_ratio.2,log_partition.1,gain_bounds.2]
  · linarith only [h₂,E_bounds.2,log_two.1,log_ratio.1,log_partition.2,gain_bounds.1]

end Scalar

theorem two_sender_converse : TwoSenderConverse :=
  (Spin.capacity_cut Scalar.field_ok Scalar.point_ok).trans_lt
    (Scalar.rate_bounds.2.trans (by norm_num))

end AdderBounds
