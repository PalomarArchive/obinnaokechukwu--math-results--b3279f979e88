module
public import Patience.ButsonMinorMomentFouvryOutsideDirichlet
public import Patience.ButsonMinorMomentFouvryTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The source broad minor-arc complement of height X^(1/10),
proved using the actual Fouvry–Tenenbaum theorem and Dirichlet. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Asymptotics
noncomputable section

private theorem fouvryOutside_ratio_le {X q y : ℝ} (hX : 2≤X)
    (hq0 : X^((1:ℝ)/10)≤q) (hq1 : q≤2*X^((9:ℝ)/10))
    (hy0 : 0≤y) (hy : y≤X^((1:ℝ)/100)) :
    y≤Real.sqrt X ∧
      Real.sqrt y/Real.sqrt (Real.sqrt X)+1/Real.sqrt q+Real.sqrt (q*y/X)
        ≤ 4*X^((-9:ℝ)/200) := by
  have hx : 0<X := by linarith
  have hx1 : 1≤X := by linarith
  have hq : 0<q := (Real.rpow_pos_of_pos hx _).trans_le hq0
  have hyX : y≤Real.sqrt X :=
    hy.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hyS : Real.sqrt y≤X^((1:ℝ)/200) := by
    rw [show (1:ℝ)/200=((1:ℝ)/100)*(1/2) by ring,Real.rpow_mul hx.le,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hy
  have hXQ : Real.sqrt (Real.sqrt X)=X^((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow X,Real.sqrt_eq_rpow,←Real.rpow_mul hx.le]
    norm_num
  have hA : Real.sqrt y/Real.sqrt (Real.sqrt X)≤X^((-9:ℝ)/200) := by
    rw [hXQ]
    refine (div_le_div_of_nonneg_right hyS (Real.rpow_nonneg hx.le _)).trans ?_
    rw [←Real.rpow_sub hx]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hqs : X^((1:ℝ)/20)≤Real.sqrt q := by
    rw [show (1:ℝ)/20=((1:ℝ)/10)*(1/2) by ring,Real.rpow_mul hx.le,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hq0
  have hB : 1/Real.sqrt q≤X^((-9:ℝ)/200) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hx _) hqs).trans ?_
    rw [one_div,←Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hC : Real.sqrt (q*y/X) ≤ 2*X^((-9:ℝ)/200) := by
    have hxy : q*y/X≤4*X^((-9:ℝ)/100) := by
      calc
        _ ≤ (2*X^((9:ℝ)/10))*X^((1:ℝ)/100)/X :=
          div_le_div_of_nonneg_right (mul_le_mul hq1 hy hy0 (by positivity)) hx.le
        _ = 2*X^((-9:ℝ)/100) := by
          rw [mul_assoc,←Real.rpow_add hx,mul_div_assoc,←Real.rpow_sub_one hx.ne']
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hx.le _)
    refine (Real.sqrt_le_sqrt hxy).trans_eq ?_
    have h4 : Real.sqrt (4:ℝ)=2 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),h4,Real.sqrt_eq_rpow,←Real.rpow_mul hx.le]
    norm_num
  exact ⟨hyX,by linarith⟩

/-- Outside the literal height-X^(1/10) source arcs, the actual
friable wave has the uniform absolute broad-minor power saving.
The threshold and denominator are the actual Dirichlet ones. -/
theorem fouvryOutsideMajor_absolute_eventual :
    ∀ᶠ X : ℕ in atTop, ∀ y θ : ℝ, 3≤y → y≤(X:ℝ)^((1:ℝ)/100) →
      θ∈smoothMinorArcs true X ((X:ℝ)^((1:ℝ)/10)) →
      ‖smoothCircleWave X y θ‖≤(86400*(1+4*π))*(X:ℝ)^(1-(7:ℝ)/200) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : 0<(1:ℝ)/100)).bound
    (by norm_num : (0:ℝ)<1)
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog
  filter_upwards [hc,eventually_ge_atTop (2:ℕ)] with X hLX hX
  intro y θ hy0 hy hθ
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hx2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hx1 : (1:ℝ)≤X := by linarith
  have hlogX := Real.log_nonneg hx1
  have hp := Real.pi_pos
  obtain ⟨a,q,hq,_,ha,hq0,hq1,hη⟩ := fouvryOutsideMajor_approximant (by omega : 0<X) hθ
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hq1' : (1:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hyX, hroot⟩ := fouvryOutside_ratio_le hx2 hq0.le hq1 (by linarith) hy
  have h := fouvryTenenbaum13_integer_source hq ha hy0 hyX θ
  have hqX : (q:ℝ)≤(X:ℝ)^2 := by
    refine hq1.trans ?_
    have hxx : (X:ℝ)^((9:ℝ)/10)≤X := by
      nth_rw 2 [←Real.rpow_one (X:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hx2 hx.le]
  have hlog3 : Real.log ((q:ℝ)*X)≤3*Real.log X := by
    have hh : (q:ℝ)*X≤(X:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hqX hx.le]
    refine (Real.log_le_log (by positivity) hh).trans_eq ?_
    rw [Real.log_pow]
    norm_num
  have hlog3nonneg : 0≤Real.log ((q:ℝ)*X) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1' hx1)
  have hlogPow := pow_le_pow_left₀ hlog3nonneg hlog3 3
  have hpert : 1+(X:ℝ)*|θ-(a:ℝ)/q|≤2 := by
    have hle := mul_le_mul_of_nonneg_left hη hx.le
    rw [mul_one_div,div_self hx.ne'] at hle
    linarith
  have hl : (Real.log X)^3≤(X:ℝ)^((1:ℝ)/100) := by
    change ‖(Real.log (X:ℝ))^(3:ℝ)‖ ≤ 1*‖(X:ℝ)^((1:ℝ)/100)‖ at hLX
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hlogX 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at hLX
    exact hLX
  refine h.trans ?_
  calc
    _ ≤ (400*(1+4*π))*(X:ℝ)*(3*Real.log X)^3 *
          (4*(X:ℝ)^((-9:ℝ)/200))*2 := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hlogPow (by positivity)
        · exact hroot
        · positivity
        · positivity
      · exact hpert
      · positivity
      · positivity
    _ = (86400*(1+4*π))*(X:ℝ)*((Real.log X)^3)*(X:ℝ)^((-9:ℝ)/200) := by ring
    _ ≤ (86400*(1+4*π))*(X:ℝ)*((X:ℝ)^((1:ℝ)/100))*(X:ℝ)^((-9:ℝ)/200) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc ((86400*(1+4*π))*(X:ℝ)),←Real.rpow_add hx]
      rw [show (1:ℝ)/100+(-9)/200= -(7:ℝ)/200 by norm_num]
      nth_rw 1 [←Real.rpow_one (X:ℝ)]
      rw [mul_assoc,←Real.rpow_add hx]
      ring

end
end Patience.Sharp
