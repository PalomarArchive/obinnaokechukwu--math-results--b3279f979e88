module
public import Patience.ButsonMinorMomentHarperFarNear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact feasibility and exponent simplification for the larger
perturbation part of Harper Proposition 4. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The actual retained near-window forces every shifted cell
into the true short-progression size conditions. -/
theorem harperFarNear_size_eventual {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (q K : ℕ) (η : ℝ), 0<q → 16≤K →
        (K:ℝ)≤(X:ℝ)^((1:ℝ)/100) → (q:ℝ)≤(K:ℝ)*(log (X:ℝ))^12 →
        0<η → η≤(K:ℝ)^2*y*(log (X:ℝ))^12/(X:ℝ) →
        let M := (q:ℝ)*(X:ℝ)*η
        let Z := 1/((q:ℝ)*(K:ℝ)*η)
        (K:ℝ)/2≤M →
        K≤X ∧ q≤X ∧ M≤X ∧ (q:ℝ)*y≤Z ∧ 2*Z≤X := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hlpow := (isLittleO_log_rpow_rpow_atTop (36:ℝ)
    (by norm_num : (0:ℝ)<1/100)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually hlpow,hl.eventually_ge_atTop 1,
    harperCutoff_eventually hκ,eventually_ge_atTop (1:ℕ)]
    with X hLp hL hy hX
  dsimp only
  intro q K η hq hK hKX hqK hη hηMax hMlow
  let L := log (X:ℝ)
  let y := saddleCutoff κ X
  let M := (q:ℝ)*(X:ℝ)*η
  let Z := 1/((q:ℝ)*(K:ℝ)*η)
  let P := (X:ℝ)^((1:ℝ)/100)
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hK16 : (16:ℝ)≤K := by exact_mod_cast hK
  have hK0 : (0:ℝ)<K := by linarith
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hP : 0≤P := by dsimp [P]; positivity
  have hL1 : 1≤L := hL
  have hL0 : 0≤L := by linarith
  have hLog : L^36≤P := by
    change ‖L^(36:ℝ)‖≤1*‖P‖ at hLp
    rw [show (36:ℝ)=((36:ℕ):ℝ) by norm_num,rpow_natCast,
      norm_of_nonneg (pow_nonneg hL0 36),norm_of_nonneg hP,one_mul] at hLp
    exact hLp
  have hPX (d : ℕ) (hd : d≤100) : P^d≤X := by
    dsimp [P]
    rw [←rpow_natCast,←rpow_mul hX0.le]
    nth_rw 2 [←rpow_one (X:ℝ)]
    exact rpow_le_rpow_of_exponent_le hX1 (by
      have h : (d:ℝ)≤100 := by exact_mod_cast hd
      linarith)
  have hL12 : L^12≤P := (pow_le_pow_right₀ hL1 (by norm_num : 12≤36)).trans hLog
  have hL24 : L^24≤P := (pow_le_pow_right₀ hL1 (by norm_num : 24≤36)).trans hLog
  have hyP : y≤P := hy.2
  have hP' : P≤(X:ℝ) := by simpa only [pow_one] using hPX 1 (by norm_num)
  have hKy : K≤X := by exact_mod_cast hKX.trans hP'
  have hqP : (q:ℝ)≤P^2 := hqK.trans
    ((mul_le_mul hKX hL12 (pow_nonneg hL0 12) hP).trans_eq (by ring))
  have hqX : q≤X := by exact_mod_cast hqP.trans (hPX 2 (by norm_num))
  have hM : M≤X := by
    have hh := mul_le_mul_of_nonneg_left hηMax (show 0≤(q:ℝ)*(X:ℝ) by positivity)
    refine hh.trans ?_
    have he : (q:ℝ)*(X:ℝ)*((K:ℝ)^2*y*L^12/(X:ℝ))=(q:ℝ)*(K:ℝ)^2*y*L^12 := by field_simp
    rw [he]
    calc
      _ ≤ P^2*P^2*P*P := by gcongr
      _ = P^6 := by ring
      _ ≤ X := hPX 6 (by norm_num)
  have hZ : (q:ℝ)*y≤Z := by
    dsimp [Z]
    apply (le_div_iff₀ (show 0<(q:ℝ)*(K:ℝ)*η by positivity)).2
    have hh := mul_le_mul_of_nonneg_left hηMax (show 0≤(q:ℝ)^2*(K:ℝ)*y by positivity)
    have he : ((q:ℝ)*y)*((q:ℝ)*(K:ℝ)*η)=(q:ℝ)^2*(K:ℝ)*y*η := by ring
    rw [he]
    refine hh.trans ?_
    rw [show (q:ℝ)^2*(K:ℝ)*y*((K:ℝ)^2*y*L^12/(X:ℝ))=
      ((q:ℝ)^2*(K:ℝ)^3*y^2*L^12)/(X:ℝ) by ring]
    apply (div_le_one hX0).2
    calc
      _ ≤ (P^2)^2*P^3*P^2*P := by gcongr
      _ = P^10 := by ring
      _ ≤ X := hPX 10 (by norm_num)
  have hZ' : 2*Z≤X := by
    have hEq : Z=(X:ℝ)/(M*(K:ℝ)) := by dsimp [Z,M]; field_simp
    rw [hEq,←mul_div_assoc]
    apply (div_le_iff₀ (show 0<M*(K:ℝ) by positivity)).2
    have hM0 : 0<M := by dsimp [M]; positivity
    have hMk : (2:ℝ)≤M*(K:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hMlow hK0.le
      have h' := mul_le_mul_of_nonneg_right hK16 hK0.le
      nlinarith only [hh,h',hK16]
    nlinarith only [mul_le_mul_of_nonneg_left hMk hX0.le]
  exact ⟨hKy,hqX,hM,hZ,hZ'⟩

end
end Patience.Sharp
