module
public import Patience.ButsonMinorMomentHarperParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Source denominator ceilings and absorption scales for
Harper's moderate-amplitude separated-value count. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- The actual source integer parameter K dominates log⁸X.
This suffices to absorb the far cell estimate under the same
v² budget already used for Proposition 3. -/
theorem harperK_log_eight_le {L v : ℝ} (hL : 2≤L) (hv0 : 0<v) (hv1 : v≤1) :
    L^8≤(⌊((1/v)*L)^10⌋₊:ℝ) := by
  let z := (1/v)*L
  have hL0 : 0≤L := by linarith
  have hv : 1≤1/v := (le_div_iff₀ hv0).2 (by simpa using hv1)
  have hz : L≤z := by dsimp [z]; simpa using mul_le_mul_of_nonneg_right hv hL0
  have hz2 : 2≤z := hL.trans hz
  have hFloor : z^10<(⌊z^10⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hBig := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hz2 10
  have hLower : z^10/2≤(⌊z^10⌋₊:ℝ) := by norm_num at hBig; linarith
  have hL2 : (2:ℝ)≤L^2 := (by norm_num : (2:ℝ)≤2^2).trans
    (pow_le_pow_left₀ (by norm_num) hL 2)
  have hL10 : 2*L^8≤L^10 := by
    have he := mul_le_mul_of_nonneg_right hL2 (pow_nonneg hL0 8)
    convert he using 1; ring
  exact (by linarith : L^8≤L^10/2).trans
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hL0 hz 10) (by norm_num)).trans hLower)

/-- Actual denominator cap Q and radii for Harper's (4.1) branch. -/
theorem harperModerate_params_eventual {κ : ℕ} (hκ : 0<κ) (C : ℝ) (hC : 0≤C) :
    ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ v : ℝ, (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤1 →
        let K := ⌊((1/v)*log (X:ℝ))^10⌋₊
        let Q := ⌊(K:ℝ)*(log (X:ℝ))^12⌋₊
        16≤K ∧ K≤Q ∧ (Q:ℝ)≤(X:ℝ)^((2:ℝ)/100) ∧
        (K:ℝ)^2*y*(log (X:ℝ))^12/(X:ℝ)≤1/2 ∧
        C*(log (X:ℝ))^5*(K:ℝ)^(-(3:ℝ)/4)≤v^2/4 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hLp := (isLittleO_log_rpow_rpow_atTop (12:ℝ)
    (by norm_num : (0:ℝ)<1/100)).bound (by norm_num : (0:ℝ)<1)
  have hXp : Tendsto (fun X : ℕ => (X:ℝ)^((96:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<96/100)).comp ht
  filter_upwards [harperLocalization_parameters_eventual hκ C hC,
    harperCutoff_eventually hκ,ht.eventually hLp,hXp.eventually_ge_atTop 2,
    hl.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with X hParam hy hLp hXp hlog hX
  dsimp only
  intro v hv hv1
  let L := log (X:ℝ)
  let K := ⌊((1/v)*L)^10⌋₊
  let Q := ⌊(K:ℝ)*L^12⌋₊
  let y := saddleCutoff κ X
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX1
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  have hL : 2≤L := hlog
  have hL1 : 1≤L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  obtain ⟨hK,hKX,_,_,_,_,hErr⟩ := hParam v hv hv1
  change 2≤(K:ℝ) at hK
  change (K:ℝ)≤(X:ℝ)^((1:ℝ)/100) at hKX
  change C*L^2*(K:ℝ)^(-(7:ℝ)/20)≤v^2/4 at hErr
  have hK0 : (0:ℝ)<K := by linarith
  have hKL : L^8≤(K:ℝ) := harperK_log_eight_le hL hv0 hv1
  have hK16 : 16≤K := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hL 8
    have h : (16:ℝ)≤K := (by norm_num : (16:ℝ)≤2^8).trans (hh.trans hKL)
    exact_mod_cast h
  have hLog : L^12≤(X:ℝ)^((1:ℝ)/100) := by
    change ‖L^(12:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/100)‖ at hLp
    rwa [show (12:ℝ)=((12:ℕ):ℝ) by norm_num,rpow_natCast,
      norm_of_nonneg (pow_nonneg hL0.le 12),norm_of_nonneg (rpow_nonneg hX0.le _),one_mul] at hLp
  have hKQ : K≤Q := Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg K) (one_le_pow₀ hL1))
  have hQ : (Q:ℝ)≤(X:ℝ)^((2:ℝ)/100) := by
    refine (Nat.floor_le (show 0≤(K:ℝ)*L^12 by positivity)).trans
      ((mul_le_mul hKX hLog (by positivity) (by positivity)).trans_eq ?_)
    rw [←rpow_add hX0]
    norm_num
  have hη : (K:ℝ)^2*y*L^12/(X:ℝ)≤1/2 := by
    have hyP : y≤(X:ℝ)^((1:ℝ)/100) := hy.2
    have hy0 : 0≤y := (by norm_num : (0:ℝ)≤3).trans hy.1
    have hh : (K:ℝ)^2*y*L^12≤(X:ℝ)^((4:ℝ)/100) := calc
      _ ≤ ((X:ℝ)^((1:ℝ)/100))^2*(X:ℝ)^((1:ℝ)/100)*(X:ℝ)^((1:ℝ)/100) := by gcongr
      _ = _ := by
        rw [←rpow_natCast,←rpow_mul hX0.le,←rpow_add hX0,←rpow_add hX0]
        norm_num
    refine (div_le_div_of_nonneg_right hh hX0.le).trans ?_
    rw [←rpow_sub_one hX0.ne']
    have he : (4:ℝ)/100-1= -((96:ℝ)/100) := by norm_num
    rw [he,rpow_neg hX0.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hXp
  have hL3 : L^3≤(K:ℝ)^((2:ℝ)/5) := by
    have hh : L^3≤(L^8)^((2:ℝ)/5) := by
      rw [←rpow_natCast L 8,←rpow_mul hL0.le,←rpow_natCast L 3]
      exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact hh.trans (rpow_le_rpow (by positivity) hKL (by norm_num))
  refine ⟨hK16,hKQ,hQ,hη,?_⟩
  have hh : L^5*(K:ℝ)^(-(3:ℝ)/4)≤L^2*(K:ℝ)^(-(7:ℝ)/20) := by
    calc
      _ = L^2*L^3*(K:ℝ)^(-(3:ℝ)/4) := by ring
      _ ≤ L^2*(K:ℝ)^((2:ℝ)/5)*(K:ℝ)^(-(3:ℝ)/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by positivity)) (by positivity)
      _ = _ := by rw [mul_assoc,←rpow_add hK0]; norm_num
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hh hC).trans
    (by simpa only [mul_assoc] using hErr)

end
end Patience.Sharp
