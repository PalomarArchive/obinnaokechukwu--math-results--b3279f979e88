module
public import Patience.ButsonMinorMomentFouvryTheorem
public import Patience.ButsonMinorMomentDiscrepancyRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual integer-scale Fouvry–Tenenbaum application to
Harper §4's large rational denominator range. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Asymptotics
noncomputable section

private theorem harperLarge_ratio_bound {X M q y : ℝ}
    (hX : 1≤X) (hM : X^((97:ℝ)/100)≤M)
    (hq0 : X^((9:ℝ)/20)≤q) (hq1 : q≤X^((3:ℝ)/5))
    (hy0 : 0≤y) (hy : y≤X^((1:ℝ)/100)) :
    y≤Real.sqrt M ∧
      Real.sqrt y/Real.sqrt (Real.sqrt M) + 1/Real.sqrt q + Real.sqrt (q*y/M) ≤
        3*X^((-9:ℝ)/50) := by
  have hp : 0<X := by linarith
  have hm : 0<M := (Real.rpow_pos_of_pos hp _).trans_le hM
  have hq : 0<q := (Real.rpow_pos_of_pos hp _).trans_le hq0
  have hY : Real.sqrt y ≤ X^((1:ℝ)/200) := by
    rw [show (1:ℝ)/200=((1:ℝ)/100)*(1/2) by ring, Real.rpow_mul hp.le, ←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hy
  have hHalf : X^((97:ℝ)/200)≤Real.sqrt M := by
    rw [show (97:ℝ)/200=((97:ℝ)/100)*(1/2) by ring, Real.rpow_mul hp.le,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hM
  have hyM : y≤Real.sqrt M := hy.trans
    ((Real.rpow_le_rpow_of_exponent_le hX (by norm_num)).trans hHalf)
  have hquarter : X^((97:ℝ)/400)≤Real.sqrt (Real.sqrt M) := by
    rw [show (97:ℝ)/400=((97:ℝ)/200)*(1/2) by ring,Real.rpow_mul hp.le,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hHalf
  have hhq : X^((9:ℝ)/40)≤Real.sqrt q := by
    rw [show (9:ℝ)/40=((9:ℝ)/20)*(1/2) by ring,Real.rpow_mul hp.le,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hq0
  have hA : Real.sqrt y/Real.sqrt (Real.sqrt M)≤X^((-9:ℝ)/50) := by
    calc
      _ ≤ X^((1:ℝ)/200)/X^((97:ℝ)/400) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hp _) hquarter |>.trans
          (div_le_div_of_nonneg_right hY (by positivity))
      _ = X^((-19:ℝ)/80) := by rw [←Real.rpow_sub hp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hB : 1/Real.sqrt q≤X^((-9:ℝ)/50) := by
    calc
      _ ≤ 1/X^((9:ℝ)/40) := div_le_div_of_nonneg_left (by norm_num)
        (Real.rpow_pos_of_pos hp _) hhq
      _ = X^((-9:ℝ)/40) := by rw [one_div,←Real.rpow_neg hp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hC : Real.sqrt (q*y/M)≤X^((-9:ℝ)/50) := by
    have ht : q*y/M ≤ X^((-9:ℝ)/25) := by
      calc
        _ ≤ (X^((3:ℝ)/5)*X^((1:ℝ)/100))/X^((97:ℝ)/100) :=
          (div_le_div_of_nonneg_left (mul_nonneg hq.le hy0) (Real.rpow_pos_of_pos hp _) hM).trans
            (div_le_div_of_nonneg_right
              (mul_le_mul hq1 hy hy0 (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg hp.le _))
        _ = _ := by rw [←Real.rpow_add hp,←Real.rpow_sub hp]; norm_num
    refine (Real.sqrt_le_sqrt ht).trans_eq ?_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    norm_num
  exact ⟨hyM,by linarith⟩

/-- The actual high-denominator pointwise bound at the exact source
row scales, before absorbing the logarithmic factor. -/
theorem harperLargeDenominator_wave_le {X M q a : ℕ}
    (hX : 0<X) (hM0 : (X:ℝ)^((97:ℝ)/100)≤M) (hM1 : M≤X)
    (hq0 : (X:ℝ)^((9:ℝ)/20)≤q) (hq1 : (q:ℝ)≤(X:ℝ)^((3:ℝ)/5))
    (ha : a.Coprime q) {y θ : ℝ} (hy0 : 3≤y) (hy : y≤(X:ℝ)^((1:ℝ)/100))
    (hθ : |θ-(a:ℝ)/q|≤1/(X:ℝ)) :
    ‖smoothCircleWave M y θ‖≤(19200*(1+4*π))*(M:ℝ)*
      (Real.log X)^3*(X:ℝ)^((-9:ℝ)/50) := by
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hm : (0:ℝ)<M := (Real.rpow_pos_of_pos hx _).trans_le hM0
  have hq : (0:ℝ)<q := (Real.rpow_pos_of_pos hx _).trans_le hq0
  have hM : 0<M := by exact_mod_cast hm
  have hq' : 0<q := by exact_mod_cast hq
  have hm1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hq1' : (1:ℝ)≤q := by exact_mod_cast hq'
  obtain ⟨hyM,hroot⟩ := harperLarge_ratio_bound hx1 hM0 hq0 hq1 (by linarith) hy
  have h := fouvryTenenbaum13_integer_source hq' ha hy0 hyM θ
  have hqX : (q:ℝ)≤X := hq1.trans (by
    nth_rw 2 [←Real.rpow_one (X:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hlog : Real.log ((q:ℝ)*M)≤2*Real.log X := by
    have he : (q:ℝ)*M≤(X:ℝ)*X :=
      mul_le_mul hqX (by exact_mod_cast hM1) hm.le hx.le
    refine (Real.log_le_log (by positivity) he).trans_eq ?_
    rw [Real.log_mul hx.ne' hx.ne']
    ring
  have hlog0 : 0≤Real.log ((q:ℝ)*M) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1' hm1)
  have hlogp := pow_le_pow_left₀ hlog0 hlog 3
  have hpert : 1+(M:ℝ)*|θ-(a:ℝ)/q|≤2 := by
    have hb := mul_le_mul (show (M:ℝ)≤X by exact_mod_cast hM1) hθ
      (abs_nonneg _) hx.le
    rw [mul_one_div,div_self hx.ne'] at hb
    linarith
  have hπ := Real.pi_pos
  refine h.trans ?_
  calc
    _ ≤ (400*(1+4*π))*(M:ℝ)*(2*Real.log X)^3 *
          (3*(X:ℝ)^((-9:ℝ)/50))*2 := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hlogp (by positivity)
        · exact hroot
        · positivity
        · positivity
      · exact hpert
      · positivity
      · positivity
    _ = _ := by ring

/-- For all sufficiently large integer scales, the logarithm is
absorbed and the actual high-denominator wave gives Harper's
M/X^(3/20) bound. -/
theorem harperLargeDenominator_wave_eventual :
    ∀ᶠ X : ℕ in atTop, ∀ M q a : ℕ,
      (X:ℝ)^((97:ℝ)/100)≤M → M≤X →
      (X:ℝ)^((9:ℝ)/20)≤q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) →
      a.Coprime q → ∀ y θ : ℝ, 3≤y → y≤(X:ℝ)^((1:ℝ)/100) →
      |θ-(a:ℝ)/q|≤1/(X:ℝ) →
      ‖smoothCircleWave M y θ‖≤(19200*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : 0<(3:ℝ)/100)).bound
    (by norm_num : (0:ℝ)<1)
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog
  filter_upwards [hc, eventually_ge_atTop (1:ℕ)] with X hL hX
  intro M q a hM0 hM1 hq0 hq1 ha y θ hy0 hy hθ
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hl : (Real.log X)^3 ≤ (X:ℝ)^((3:ℝ)/100) := by
    change ‖(Real.log (X:ℝ))^(3:ℝ)‖ ≤ 1*‖(X:ℝ)^((3:ℝ)/100)‖ at hL
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at hL
    exact hL
  refine (harperLargeDenominator_wave_le hX hM0 hM1 hq0 hq1 ha hy0 hy hθ).trans ?_
  have hπ := Real.pi_pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
    (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [mul_assoc,←Real.rpow_add hx]
  rw [show (3:ℝ)/100+(-9)/50= -((3:ℝ)/20) by norm_num,Real.rpow_neg hx.le]
  ring


private theorem harperFriableRow_eq_difference (M : ℕ) (y θ : ℝ) :
    (∑ m∈momentFriableRow M y, smoothCircleChar ((m:ℝ)*θ)) =
      smoothCircleWave (2*M) y θ-smoothCircleWave M y θ := by
  classical
  have hf : (friables (2*M) y).filter (fun m : ℕ => ¬M<m) = friables M y := by
    ext m
    simp only [mem_filter,mem_friables_iff]
    constructor
    · rintro ⟨⟨_,hp,hs⟩,hm⟩
      exact ⟨le_of_not_gt hm,hp,hs⟩
    · rintro ⟨hm,hp,hs⟩
      exact ⟨⟨by omega,hp,hs⟩,not_lt_of_ge hm⟩
  unfold momentFriableRow smoothCircleWave
  rw [eq_sub_iff_add_eq,←hf,Finset.sum_filter_add_sum_filter_not]

/-- Harper's actual dyadic friable row receives the large-denominator
Fouvry–Tenenbaum estimate with precisely the source phase restriction
and the prescribed uniform X^(-3/20) saving. -/
theorem harperLargeDenominator_friableRow_eventual :
    ∀ᶠ X : ℕ in atTop, ∀ M q a : ℕ,
      (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        (X:ℝ)^((9:ℝ)/20)≤q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) →
      a.Coprime q → ∀ y θ : ℝ, 3≤y → y≤(X:ℝ)^((1:ℝ)/100) →
      |θ-(a:ℝ)/q|≤1/((q:ℝ)*(X:ℝ)^((11:ℝ)/20)) →
      ‖∑ m∈momentFriableRow M y, smoothCircleChar ((m:ℝ)*θ)‖ ≤
        (57600*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20) := by
  filter_upwards [harperLargeDenominator_wave_eventual, eventually_ge_atTop (1:ℕ)] with X hwave hX
  intro M q a hM hMX hq0 hq1 ha y θ hy0 hy hθ
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hXq : (X:ℝ)≤(q:ℝ)*(X:ℝ)^((11:ℝ)/20) := by
    have hh := mul_le_mul_of_nonneg_right hq0 (Real.rpow_nonneg hx.le ((11:ℝ)/20))
    rw [←Real.rpow_add hx,show (9:ℝ)/20+11/20=1 by norm_num,Real.rpow_one] at hh
    exact hh
  have hθ' : |θ-(a:ℝ)/q|≤1/(X:ℝ) := hθ.trans (div_le_div_of_nonneg_left (by norm_num) hx hXq)
  have hm0 : M≤X := by omega
  have hb := hwave M q a hM hm0 hq0 hq1 ha y θ hy0 hy hθ'
  have hM2 : (X:ℝ)^((97:ℝ)/100)≤(2*M:ℕ) :=
    hM.trans (by exact_mod_cast (show M≤2*M by omega))
  have hb2 := hwave (2*M) q a hM2 hMX hq0 hq1 ha y θ hy0 hy hθ'
  rw [harperFriableRow_eq_difference]
  refine (norm_sub_le _ _).trans ((add_le_add hb2 hb).trans_eq ?_)
  push_cast
  ring

end
end Patience.Sharp
