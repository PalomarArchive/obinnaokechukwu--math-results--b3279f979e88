module
public import Patience.ButsonMinorMomentHarperArcRow

/-! Harper Proposition 3: each dyadic row is small if the
original Dirichlet denominator or phase lies outside the
source localization window. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The source far-arc dichotomy gives the uniform K^(-2/5)
saving on each actual near-zero dyadic row. -/
theorem harperFarRow_card_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (M q a : ℕ) (K η : ℝ),
        (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        (X:ℝ)/(2*y*K)≤M → 1≤K → K≤(X:ℝ)^((1:ℝ)/10) →
        0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        (K*(log (X:ℝ))^12≤q ∨ K^2*y*(log (X:ℝ))^12/(X:ℝ)≤|η|) →
        (((momentFriableRow M y).filter (fun m : ℕ =>
          ‖(((m:ℝ)*((a:ℝ)/(q:ℝ)+η)):UnitAddCircle)‖≤1/√K)).card:ℝ) ≤
          C*((friables (2*M) y).card:ℝ)*K^(-(2:ℝ)/5) := by
  obtain ⟨C,hC,hrow⟩ := harperFriableRow_arc_upper_eventual hκ
  refine ⟨4*C,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrow,ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    saddleCutoff_admissible (show 0<κ by omega)] with X hrow hlog hX hy
  dsimp only
  intro M q a K η hM hMX hML hK hKX hq hqX ha hη hfar
  let y := saddleCutoff κ X
  let J : ℕ := ⌊√K⌋₊
  let H := (q:ℝ)*(1+|(M:ℝ)*η|)
  let L := log (X:ℝ)
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hK0 : 0<K := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hMη : |(M:ℝ)*η|=(M:ℝ)*|η| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg M)]
  have hH : K*L^12/2≤H := by
    rcases hfar with hqLarge | hηLarge
    · have hh : (q:ℝ)≤H := by dsimp [H]; nlinarith only [mul_nonneg hq0.le (abs_nonneg ((M:ℝ)*η))]
      nlinarith only [hqLarge,hh,show 0≤K*L^12 by positivity]
    · have hprod := mul_le_mul hML hηLarge (by positivity : 0≤K^2*y*L^12/(X:ℝ))
        (show 0≤(M:ℝ) by positivity)
      have hR : (X:ℝ)/(2*y*K)*(K^2*y*L^12/(X:ℝ))=K*L^12/2 := by field_simp
      rw [hR] at hprod
      have hh : (M:ℝ)*|η|≤H := by
        dsimp [H]
        rw [hMη]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hq1)
          (show 0≤(M:ℝ)*|η| by positivity),hq1]
      exact hprod.trans hh
  have hRsqrt : √K≤(X:ℝ)^((1:ℝ)/20) := by
    refine (sqrt_le_sqrt hKX).trans_eq ?_
    rw [sqrt_eq_rpow,←rpow_mul hX0.le]
    norm_num
  have hJ : (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) := (Nat.floor_le (sqrt_nonneg _)).trans hRsqrt
  have hδ : 1/√K≤K^(-(2:ℝ)/5) := by
    rw [sqrt_eq_rpow,one_div,←rpow_neg hK0.le]
    exact rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hJ' : 1/((J:ℝ)+1)≤K^(-(2:ℝ)/5) :=
    (one_div_le_one_div_of_le (sqrt_pos.mpr hK0) (Nat.lt_floor_add_one _).le).trans hδ
  have hLog : L^((9:ℝ)/2)*H^(-(2:ℝ)/5) ≤ 2*K^(-(2:ℝ)/5) := by
    have hl : 1≤L := hlog
    have hL : 0<L := zero_lt_one.trans_le hl
    have hW := rpow_le_rpow_of_nonpos (show 0<K*L^12/2 by positivity) hH
      (by norm_num : -(2:ℝ)/5≤0)
    have hLpow : (L^12)^(-(2:ℝ)/5)=L^(-(24:ℝ)/5) := by
      rw [←rpow_natCast,←rpow_mul hL.le]
      norm_num
    have ht : L^((9:ℝ)/2)*L^(-(24:ℝ)/5)≤1 := by
      rw [←rpow_add hL]
      exact rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
    have h2 : (2:ℝ)^((2:ℝ)/5)≤2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2:ℝ)/5≤1)).trans_eq (rpow_one _)
    calc
      _ ≤ L^((9:ℝ)/2)*(K*L^12/2)^(-(2:ℝ)/5) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ = (L^((9:ℝ)/2)*L^(-(24:ℝ)/5))*(2:ℝ)^((2:ℝ)/5)*K^(-(2:ℝ)/5) := by
        rw [div_rpow (by positivity) (by norm_num),mul_rpow hK0.le (by positivity),hLpow]
        have h2' : ((2:ℝ)^(-(2:ℝ)/5))⁻¹=(2:ℝ)^((2:ℝ)/5) := by
          rw [←rpow_neg (by norm_num : (0:ℝ)≤2)]
          congr 1
          ring
        rw [div_eq_mul_inv (K^(-(2:ℝ)/5)*L^(-(24:ℝ)/5)) ((2:ℝ)^(-(2:ℝ)/5)),h2']
        ring
      _ ≤ 1*2*K^(-(2:ℝ)/5) :=
        mul_le_mul_of_nonneg_right (mul_le_mul ht h2 (by positivity) (by norm_num)) (by positivity)
      _ = _ := by ring
  have hh := hrow M q a J hM hMX hq hqX ha hJ η (1/√K) (by positivity) hη
  refine hh.trans ?_
  have he : 1/√K+1/((J:ℝ)+1)+L^((9:ℝ)/2)*H^(-(2:ℝ)/5)≤4*K^(-(2:ℝ)/5) :=
    (add_le_add (add_le_add hδ hJ') hLog).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0≤C*((friables (2*M) y).card:ℝ))).trans_eq (by ring)

end
end Patience.Sharp
