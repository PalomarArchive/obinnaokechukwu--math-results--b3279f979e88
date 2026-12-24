module
public import Patience.ButsonMajorPerronTaylor
public import Patience.ButsonMajorPerronDamping

/-! # Central Taylor/Gaussian comparison at the actual positive saddle -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Actual source third cumulant has the scale σ₂(log y). -/
theorem smoothPerronLogThird_real_bound {a b y : ℝ} (hb : 0<b) (hba : b≤a) :
    ‖smoothPerronLogThird y (a:ℂ)‖ ≤
      (2/(1-(2:ℝ)^(-b)))*(log y)*smoothPerronRealVariance y a := by
  let c := 1-(2:ℝ)^(-b)
  have ha := hb.trans_le hba
  have hc : 0<c := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let V (p : ℕ) := (log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2
  let P (p : ℕ) := -((log (p:ℝ):ℂ)^3)*smoothPerronGeo p (a:ℂ)*
    (1+smoothPerronGeo p (a:ℂ))/(1-smoothPerronGeo p (a:ℂ))^3
  change ‖∑ p ∈ saddlePrimes y, P p‖ ≤ (2/c)*(log y)*smoothPerronRealVariance y a
  refine (norm_sum_le _ _).trans ?_
  unfold smoothPerronRealVariance
  change (∑ p ∈ saddlePrimes y, ‖P p‖) ≤ _*(∑ p ∈ saddlePrimes y, V p)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpr,hpy⟩ := mem_saddlePrimes.mp hp
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hpr.two_le
  have hp₁ : (1:ℝ)<p := by linarith
  have hp₀ : (0:ℝ)<p := by linarith
  let r := (p:ℝ)^(-a)
  let R := (p:ℝ)^a
  have hr₀ : 0<r := rpow_pos_of_pos hp₀ _
  have hr : r<1 := rpow_lt_one_of_one_lt_of_neg hp₁ (neg_neg_of_pos ha)
  have hR : 1<R := one_lt_rpow hp₁ ha
  have hd : c≤1-r := sub_le_sub_left
    ((rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p) (neg_le_neg hba)).trans
      (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp₂ (by linarith))) _
  have hpL : 0≤log (p:ℝ) := log_nonneg hp₁.le
  have hlog := log_le_log hp₀ hpy
  have hLy : 0≤log y := hpL.trans hlog
  have hrV : V p = (log (p:ℝ))^2*r/(1-r)^2 := by
    have h1 : 1-r≠0 := (sub_pos.mpr hr).ne'
    unfold V
    change (log (p:ℝ))^2*R/(R-1)^2 = _
    have hrR : r=R⁻¹ := rpow_neg hp₀.le _
    rw [hrR] at *
    field_simp [hR.ne', (sub_pos.mpr hR).ne']
  have hP : ‖P p‖ = (log (p:ℝ))^3*r*(1+r)/(1-r)^3 := by
    unfold P
    rw [smoothPerronGeo_ofReal hpr]
    change ‖-((log (p:ℝ):ℂ)^3)*(r:ℂ)*(1+(r:ℂ))/(1-(r:ℂ))^3‖ = _
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub, norm_div,
      norm_mul,norm_mul,norm_neg,norm_pow,norm_pow]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpL,abs_of_pos hr₀,
      abs_of_pos (by positivity : 0<1+r),abs_of_pos (sub_pos.mpr hr)]
  rw [hP,hrV]
  have hden : c*(1-r)^2 ≤ (1-r)^3 := by
    rw [pow_succ' (1-r) 2]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hnum : (log (p:ℝ))^3*r*(1+r) ≤ log y*(log (p:ℝ))^2*r*2 := by
    have ht := mul_le_mul hlog (show 1+r≤2 by linarith) (by positivity : 0≤1+r)
      (hpL.trans hlog)
    nlinarith only [mul_le_mul_of_nonneg_right ht
      (by positivity : 0≤(log (p:ℝ))^2*r)]
  calc
    _ ≤ (log y*(log (p:ℝ))^2*r*2)/(c*(1-r)^2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by field_simp

/-- The actual saddle exponent is quadratic up to explicitly bounded
cubic and fourth-order errors, in either imaginary direction. -/
theorem smoothPerronPhase_saddle_quadratic {x y b : ℝ} (hx : 1<x) (hy : 2≤y)
    (hb : 0<b) (ha : b≤smoothSaddle x y) (τ : ℝ) :
    let a := smoothSaddle x y
    let v := smoothPerronRealVariance y a
    let d := 1-(2:ℝ)^(-b)
    ‖smoothPerronPhase x y ((a:ℂ)+(τ:ℂ)*Complex.I) -
      (smoothPerronPhase x y (a:ℂ)-(τ^2*v/2:ℝ))‖ ≤
      (2/d)*(log y)*v*|τ|^3/6 + ((6/d^2)*(log y)^2*v)*|τ|^4/6 := by
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let d := 1-(2:ℝ)^(-b)
  let s : ℂ := if 0≤τ then Complex.I else -Complex.I
  have hs : s.re=0 := by simp [s]; split_ifs <;> simp
  have hs₁ : ‖s‖=1 := by simp [s]; split_ifs <;> simp
  have hstep : ((|τ|:ℝ):ℂ)*s=(τ:ℂ)*Complex.I := by
    unfold s
    by_cases h : 0≤τ
    · rw [ite_eq_left h,abs_of_nonneg h]
    · rw [ite_eq_right h,abs_of_neg (lt_of_not_ge h),Complex.ofReal_neg,neg_mul_neg]
  have H := smoothPerronPhase_saddle_taylor hx hy hb ha hs hs₁ (abs_nonneg τ)
  dsimp only at H ⊢
  rw [hstep] at H
  have hSquare : ((τ:ℂ)*Complex.I)^2/2*(V:ℂ)=-((τ^2*V/2:ℝ):ℂ) := by
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  rw [show smoothPerronRealVariance y (smoothSaddle x y)=V from rfl, hSquare] at H
  let Q := smoothPerronPhase x y (a:ℂ)-(τ^2*V/2:ℝ)
  let U := ((τ:ℂ)*Complex.I)^3/6*smoothPerronLogThird y (a:ℂ)
  let B := ((6/d^2)*(log y)^2*V)*|τ|^4/6
  have HU : ‖U‖ ≤ (2/d)*(log y)*V*|τ|^3/6 := by
    unfold U
    rw [norm_mul,norm_div,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have h6 : ‖(6:ℂ)‖=6 := by norm_num
    rw [h6]
    calc
      _ ≤ (|τ|^3/6)*((2/d)*(log y)*V) :=
        mul_le_mul_of_nonneg_left (smoothPerronLogThird_real_bound hb ha) (by positivity)
      _ = _ := by ring
  change ‖smoothPerronPhase x y ((a:ℂ)+(τ:ℂ)*Complex.I)-Q‖ ≤ _+B
  have H' : ‖smoothPerronPhase x y ((a:ℂ)+(τ:ℂ)*Complex.I)-(Q+U)‖≤B := by
    simpa only [Q,U,B,a,d,sub_eq_add_neg] using H
  have he : smoothPerronPhase x y ((a:ℂ)+(τ:ℂ)*Complex.I)-Q =
      (smoothPerronPhase x y ((a:ℂ)+(τ:ℂ)*Complex.I)-(Q+U))+U := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add H' HU).trans_eq (add_comm _ _))

end
end Patience.Sharp
