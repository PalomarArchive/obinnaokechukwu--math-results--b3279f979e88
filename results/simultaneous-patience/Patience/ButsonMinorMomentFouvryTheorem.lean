module
public import Patience.ButsonMinorMomentFouvryRationalBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Fouvry–Tenenbaum Theorem 13 at the integer scale used by the
Harper degree-one minor arc argument. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem fouvry_power_mono {m X y q : ℝ} (_hm : 0≤m) (h : m≤X) :
    fouvryPowerScale m y q≤fouvryPowerScale X y q := by
  unfold fouvryPowerScale
  have hs := Real.sqrt_le_sqrt h
  exact add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg y))
      (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (by positivity))
    (div_le_div_of_nonneg_right h (Real.sqrt_nonneg q)))
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))

private theorem fouvryWave_le_trivial (M : ℕ) (y α : ℝ) :
    ‖smoothCircleWave M y α‖≤(M:ℝ) := by
  unfold smoothCircleWave
  refine (norm_sum_le _ _).trans ?_
  have hnorm (n : ℕ) : ‖smoothCircleChar ((n:ℝ)*α)‖=1 := by
    simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  simp only [hnorm,sum_const,nsmul_eq_mul,mul_one]
  have hsub : friables M y⊆Icc 1 M := fun n hn =>
    mem_Icc.mpr ⟨(mem_friables_iff.mp hn).2.1,(mem_friables_iff.mp hn).1⟩
  exact_mod_cast (show (friables M y).card≤M from (card_le_card hsub).trans_eq (by simp))

/-- Fouvry–Tenenbaum §9 Theorem 13, for integer X and a reduced
rational approximant a/q. No Diophantine or pointwise premise is
assumed beyond the actual smoothness range and coprimality. The
three power scales are X√y/X^(1/4), X/√q, and X√(qy/X). -/
theorem fouvryTenenbaum13_integer {X q a : ℕ} (hq : 0<q) (ha : a.Coprime q)
    {y : ℝ} (hy : 3≤y) (hyX : y≤Real.sqrt X) (θ : ℝ) :
    ‖smoothCircleWave X y θ‖ ≤
      (400*(1+4*π))*Real.log ((q:ℝ)*X)^3 *
        fouvryPowerScale X y q * (1+(X:ℝ)*|θ-(a:ℝ)/q|) := by
  let T := Real.sqrt (X:ℝ)
  let ℓ := Real.log ((q:ℝ)*X)
  let S := fouvryPowerScale X y q
  let K := 400*ℓ^3*S
  have hT : 3≤T := hy.trans hyX
  have hTX : T*T=X := by simp [T]
  have hX9 : (9:ℝ)≤X := by nlinarith [mul_le_mul hT hT (by norm_num : (0:ℝ)≤3) (by linarith : 0≤T)]
  have hX : 0<X := by exact_mod_cast (by linarith : (0:ℝ)<X)
  have hX1 : (1:ℝ)≤X := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hℓ : 1≤ℓ := by
    have hh : (4:ℝ)≤(q:ℝ)*X := by nlinarith [mul_le_mul_of_nonneg_right hq1 (by positivity : (0:ℝ)≤X)]
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<4) hh
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hlog
    exact (by linarith [Real.log_two_gt_d9] : (1:ℝ)≤Real.log 2+Real.log 2).trans hlog
  have hSy : y^2≤S := by
    have hyr : Real.sqrt y≤Real.sqrt T := Real.sqrt_le_sqrt hyX
    have hyy := Real.sq_sqrt (by linarith : 0≤y)
    have hm : y≤Real.sqrt y*Real.sqrt T := by
      calc
        y = Real.sqrt y*Real.sqrt y := by simpa only [pow_two] using hyy.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hyr (Real.sqrt_nonneg y)
    have htr := mul_le_mul hm hyX (by linarith : 0≤y) (by positivity : 0≤Real.sqrt y*Real.sqrt T)
    have ht0 : (0:ℝ)≤T := by linarith
    have h2 : 0≤(X:ℝ)/Real.sqrt q := by positivity
    have h3 : 0≤Real.sqrt ((q:ℝ)*y)*T := by positivity
    change y^2 ≤ Real.sqrt y*T*Real.sqrt T+(X:ℝ)/Real.sqrt q+Real.sqrt ((q:ℝ)*y)*T
    nlinarith
  have hSn : 0≤S := by dsimp [S,fouvryPowerScale]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hK' : S≤K := by
    have hlogP : 1≤ℓ^3 := one_le_pow₀ hℓ
    have hZ : 1≤400*ℓ^3 := by linarith
    simpa only [one_mul,K] using mul_le_mul_of_nonneg_right hZ hSn
  have hprefix : ∀ M≤X, ‖smoothCircleWave M y ((a:ℝ)/q)‖≤K := by
    intro M hM
    by_cases hMy : y≤Real.sqrt M
    · have hM0 : 0<M := by
        by_contra! hn
        have hMZ : M=0 := by omega
        simp [hMZ] at hMy
        linarith
      have hrat := fouvryRationalWave_bound hM0 hq ha (by linarith : 1≤y) hMy
      have h1 : 0≤1+Real.log ((q:ℝ)*M) := by
        have hpos : 1≤(q:ℝ)*M := one_le_mul_of_one_le_of_one_le hq1 (by exact_mod_cast hM0)
        linarith [Real.log_nonneg hpos]
      have hlog : 1+Real.log ((q:ℝ)*M)≤2*ℓ := by
        have hle := Real.log_le_log (show 0<(q:ℝ)*M by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hM : (M:ℝ)≤X) (Nat.cast_nonneg q))
        dsimp [ℓ] at *
        linarith
      have hp := pow_le_pow_left₀ h1 hlog 3
      have hs := fouvry_power_mono (y:=y) (q:=(q:ℝ)) (Nat.cast_nonneg M)
        (by exact_mod_cast hM : (M:ℝ)≤X)
      refine hrat.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hs
        (by unfold fouvryPowerScale; positivity) (by positivity)).trans_eq ?_)
      dsimp only [S,K]
      ring
    · have hm' : (M:ℝ)≤y^2 := by
        have hsq := Real.sq_sqrt (Nat.cast_nonneg M : (0:ℝ)≤M)
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg (M:ℝ)) (le_of_not_ge hMy) 2
        linarith
      exact (fouvryWave_le_trivial M y ((a:ℝ)/q)).trans (hm'.trans (hSy.trans hK'))
  have hb := fouvry_smoothCircleWave_phase_transfer X y ((a:ℝ)/q) (θ-(a:ℝ)/q) hK hprefix
  rw [show ((a:ℝ)/q)+(θ-(a:ℝ)/q)=θ by ring] at hb
  have hAbel : 1+2*π*((X:ℝ)+1)*|θ-(a:ℝ)/q| ≤
      (1+4*π)*(1+(X:ℝ)*|θ-(a:ℝ)/q|) := by
    have hh := mul_le_mul_of_nonneg_right (show (X:ℝ)+1≤2*X by linarith)
      (mul_nonneg (show (0:ℝ)≤2*π by positivity) (abs_nonneg (θ-(a:ℝ)/q)))
    nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg X) (abs_nonneg (θ-(a:ℝ)/q))]
  refine hb.trans ((mul_le_mul_of_nonneg_left hAbel hK).trans_eq ?_)
  dsimp only [K,ℓ,S]
  ring


/-- The three exposed power terms equal the literal parenthesis
in Theorem 13 times its leading X. -/
theorem fouvryPowerScale_source {X y q : ℝ} (hX : 0<X) (hy : 0≤y) (hq : 0≤q) :
    fouvryPowerScale X y q =
      X*(Real.sqrt y/Real.sqrt (Real.sqrt X) + 1/Real.sqrt q + Real.sqrt (q*y/X)) := by
  let T := Real.sqrt X
  have ht : 0<T := Real.sqrt_pos.mpr hX
  have htt : T*T=X := by simpa only [T,pow_two] using Real.sq_sqrt hX.le
  have hs : X/Real.sqrt T=T*Real.sqrt T := by
    apply (div_eq_iff (Real.sqrt_pos.mpr ht).ne').mpr
    rw [mul_assoc,←pow_two,Real.sq_sqrt ht.le,htt]
  have hXdiv : X/T=T := (div_eq_iff ht.ne').2 htt.symm
  unfold fouvryPowerScale
  rw [Real.sqrt_div (mul_nonneg hq hy)]
  change Real.sqrt y*T*Real.sqrt T+X/Real.sqrt q+Real.sqrt (q*y)*T =
    X*(Real.sqrt y/Real.sqrt T + 1/Real.sqrt q + Real.sqrt (q*y)/T)
  calc
    _ = Real.sqrt y*(X/Real.sqrt T)+X/Real.sqrt q+Real.sqrt (q*y)*(X/T) := by
      rw [hs,hXdiv]
      ring
    _ = _ := by ring

/-- The literal source normalization of the full integer-scale
Fouvry–Tenenbaum Theorem 13. -/
theorem fouvryTenenbaum13_integer_source {X q a : ℕ} (hq : 0<q) (ha : a.Coprime q)
    {y : ℝ} (hy : 3≤y) (hyX : y≤Real.sqrt X) (θ : ℝ) :
    ‖smoothCircleWave X y θ‖ ≤
      (400*(1+4*π))*(X:ℝ)*Real.log ((q:ℝ)*X)^3 *
        (Real.sqrt y/Real.sqrt (Real.sqrt X) + 1/Real.sqrt q + Real.sqrt ((q:ℝ)*y/X)) *
        (1+(X:ℝ)*|θ-(a:ℝ)/q|) := by
  have hT : (0:ℝ)<Real.sqrt X := by linarith
  have hX : (0:ℝ)<X := Real.sqrt_pos.mp hT
  have h := fouvryTenenbaum13_integer hq ha hy hyX θ
  rw [fouvryPowerScale_source hX (by linarith : 0≤y) (Nat.cast_nonneg q)] at h
  refine h.trans_eq ?_
  ring

end
end Patience.Sharp
