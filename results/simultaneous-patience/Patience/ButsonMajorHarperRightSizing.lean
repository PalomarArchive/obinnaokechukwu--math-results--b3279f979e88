module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The ordinary Perron right-line error at the logarithmic abscissa -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- This is the literal positive truncation envelope with abscissa
`1+1/log x`, bounded by the usual logarithmic right-line error. -/
theorem smoothHarper_right_envelope_logarithmic {x T : ℝ} (hx : Real.exp 1≤x) (hT : 0<T) :
    let a := 1+(Real.log x)⁻¹
    1<a ∧ a≤2 ∧ x^a=Real.exp 1*x ∧
    2*x^a*(T*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
      (8*Real.log (2*x))*(2+2*(2*x/T)*(1+Real.log (2*x))) ≤
    16*Real.log (2*x)+(64+4*Real.exp 1*(Real.log 4+4)/Real.log 2)*
      (x/T)*(Real.log (2*x))^2 := by
  let L := Real.log x
  let M := Real.log (2*x)
  let a := 1+L⁻¹
  have hx₀ := (Real.exp_pos 1).trans_le hx
  have hL : 1≤L := by
    unfold L
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL₀ := zero_lt_one.trans_le hL
  have hM : L≤M := by
    apply Real.log_le_log hx₀
    linarith
  have hM₁ : 1≤M := hL.trans hM
  have hM₀ := zero_lt_one.trans_le hM₁
  have ha : 1<a := by unfold a; linarith [inv_pos.mpr hL₀]
  have ha' : a≤2 := by
    unfold a
    have hI := inv_anti₀ (show (0:ℝ)<1 by norm_num) hL
    norm_num at hI
    linarith
  have hxA : x^a=Real.exp 1*x := by
    unfold a
    rw [Real.rpow_add hx₀, Real.rpow_one, Real.rpow_def_of_pos hx₀]
    have hh : Real.log x*L⁻¹=1 := mul_inv_cancel₀ hL₀.ne'
    rw [hh,mul_comm]
  have hLog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hLog4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hA0 : a-1=L⁻¹ := by unfold a; ring
  have hML : L≤M^2 := hM.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hM₁) hM₀.le])
  have hTerm : a*L≤2*M^2 := mul_le_mul ha' hML hL₀.le (by norm_num)
  have hTerm' : M*(1+M)≤2*M^2 := by
    nlinarith [mul_nonneg hM₀.le (sub_nonneg.mpr hM₁)]
  refine ⟨ha,ha',hxA,?_⟩
  change 2*x^a*(T*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
    (8*M)*(2+2*(2*x/T)*(1+M)) ≤
    16*M+(64+4*Real.exp 1*(Real.log 4+4)/Real.log 2)*(x/T)*M^2
  rw [hxA,hA0,div_inv_eq_mul]
  calc
    _ = 16*M+(2*Real.exp 1*(Real.log 4+4)/Real.log 2*(x/T))*(a*L)+
      (32*(x/T))*(M*(1+M)) := by
      rw [mul_inv_rev]
      ring
    _ ≤ 16*M+(2*Real.exp 1*(Real.log 4+4)/Real.log 2*(x/T))*(2*M^2)+
      (32*(x/T))*(2*M^2) := by
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hTerm (by positivity)) _)
        (mul_le_mul_of_nonneg_left hTerm' (by positivity))
    _ = _ := by ring

end
end Patience.Sharp
