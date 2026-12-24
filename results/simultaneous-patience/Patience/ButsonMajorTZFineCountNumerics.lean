module
public import Patience.ButsonMajorTZCutoffNormalization

/-! # Numerical range for the unoptimized fixed-character zero detector -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- One common integer detector order meets both the local-zero
condition and the coarse sieve lower-prime cutoff. -/
theorem smoothTZ_fixed_count_order {B Q η : ℝ} (hB : 1≤B) (hQ : 1≤Q) (hη : 0<η) :
    ∃ m : ℕ, 0<m ∧
      32*(B*(1+η*log Q)+1)≤(m:ℝ) ∧ 1792*η*log Q≤(m:ℝ) ∧
      1+η*log Q≤(m:ℝ) ∧ (m:ℝ)≤(1794+32*(B+1))*(1+η*log Q) := by
  let H := 1+η*log Q
  let K := 1793+32*(B+1)
  let m := ⌈K*H⌉₊
  have hS : 0≤η*log Q := mul_nonneg hη.le (log_nonneg hQ)
  have hH : 1≤H := le_add_of_nonneg_right hS
  have hK₀ : 0<K := by unfold K; linarith
  have hUp : (m:ℝ)<K*H+1 := Nat.ceil_lt_add_one (by positivity)
  have hLo : K*H≤(m:ℝ) := Nat.le_ceil _
  have hBig : (1:ℝ)≤(m:ℝ) := (one_le_mul_of_one_le_of_one_le (by unfold K; linarith) hH).trans hLo
  have h1 : 32*(B*H+1)≤K*H := by
    have h := mul_le_mul_of_nonneg_right hH (by norm_num : (0:ℝ)≤32)
    have hh : 0≤(1793:ℝ)*H := by positivity
    unfold K
    nlinarith only [h,hh]
  have h2 : 1792*η*log Q≤K*H := by
    have hK : (1792:ℝ)≤K := by unfold K; linarith
    have h := mul_le_mul_of_nonneg_right hK (show 0≤H by linarith)
    unfold H at h
    linarith
  have h3 : H≤K*H := by
    exact le_mul_of_one_le_left (by linarith) (by unfold K; linarith)
  have h4 : K*H+1≤(K+1)*H := by nlinarith only [hH]
  refine ⟨m,by exact_mod_cast hBig, h1.trans hLo,h2.trans hLo,h3.trans hLo,?_⟩
  exact hUp.le.trans (h4.trans_eq (by unfold K; ring))

/-- Exact detector spacing coefficient normalization. It accounts for
the source length factor and the power from squaring the detector. -/
theorem smoothTZ_fixed_count_from_spacing {C η Q N I : ℝ} {m : ℕ}
    (hC : 0≤C) (hη : 0<η) (hI : 0≤I)
    (hm : 1+η*log Q≤(m:ℝ))
    (hCount : η*(1/2:ℝ)^(6*m+4)*N≤
      C*(1+η*log Q)*η^4*(64*(m:ℝ)/η-(m:ℝ)/(256*η))*I) :
    N≤(1024*C)*η^2*(m:ℝ)^2*exp ((6*log 2)*(m:ℝ))*I := by
  have hm₀ : (0:ℝ)≤m := Nat.cast_nonneg _
  have hExp : (2:ℝ)^(6*m+4)=16*exp ((6*log 2)*(m:ℝ)) := by
    rw [pow_add,show (2:ℝ)^4=16 by norm_num, mul_comm]
    congr 1
    rw [← rpow_natCast,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    congr 1
    ring
  have hp : 0<(2:ℝ)^(6*m+4) := by positivity
  have hProd : (2:ℝ)^(6*m+4)*(η*(1/2:ℝ)^(6*m+4)*N)=η*N := by
    rw [one_div,inv_pow]
    calc
      _ = (2:ℝ)^(6*m+4)*((2:ℝ)^(6*m+4))⁻¹*(η*N) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne',one_mul]
  have hC' := mul_le_mul_of_nonneg_left hCount hp.le
  rw [hProd,hExp] at hC'
  have hShort : 64*(m:ℝ)/η-(m:ℝ)/(256*η)≤64*(m:ℝ)/η :=
    sub_le_self _ (by positivity)
  have hUse : C*(1+η*log Q)*η^4*(64*(m:ℝ)/η-(m:ℝ)/(256*η))*I≤
      C*(m:ℝ)*η^4*(64*(m:ℝ)/η)*I := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC) (show 0≤η^4 by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ hShort (by
      apply sub_nonneg.mpr
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hη.le
      linarith) (by positivity)) hI
  refine (mul_le_mul_iff_right₀ hη).mp (hC'.trans ?_)
  refine (mul_le_mul_of_nonneg_left hUse (by positivity)).trans_eq ?_
  field_simp
  ring

end
end Patience.Sharp
end
