module

public import UniqueSums.BlockRates
public import UniqueSums.FourthRoot

@[expose] public section

/-! # Every exponent strictly above one quarter fails
As m grows, the lower minimum rate loses only 2^(-m/2), but the deficit
is at most 2^(1-2m). The gap of the two exponents defeats every fixed constant. -/
namespace UniqueSums.Extremal
open Filter Topology

private theorem choose_block_parameter {β : ℝ} (hb : 1/4<β) (C : ℝ) (_hC : 1≤C) :
    ∃ m : ℕ, 0<m ∧ C*(2:ℝ)^(β*(1-2*m)) < 2^(-((m:ℝ)+1)/2) := by
  let w:=2*β-1/2
  have hw : 0<w := by dsimp [w]; linarith
  have hQ := Real.one_lt_rpow (by norm_num : 1<(2:ℝ)) hw
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (C*(2:ℝ)^(β+1/2)) hQ
  let m:=n+1
  have h := hn.trans_le (pow_le_pow_right₀ hQ.le (show n≤m by dsimp [m]; omega))
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)] at h
  have hdiv : C<(2:ℝ)^(w*m-(β+1/2)) := by
    rw [Real.rpow_sub (by norm_num)]; exact (lt_div_iff₀ (by positivity)).mpr h
  have H := mul_lt_mul_of_pos_right hdiv (Real.rpow_pos_of_pos (by norm_num : 0<(2:ℝ)) (β*(1-2*m)))
  rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))] at H
  refine ⟨m,by dsimp [m]; omega,?_⟩
  convert H using 1; congr 1; dsimp [w]; ring

theorem larger_exponent_fails {β : ℝ} (hb : 1/4<β) (C : ℝ) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ PairUnique A B ∧
      C*(2-SP A B)^β < IN A B := by
  let C' := max C 1
  obtain ⟨m,hm,hbad⟩ := choose_block_parameter hb C' (le_max_right ..)
  let A:=supported (blockSet m); let B:=supported (blockSet m)ᶜ
  have hu : PairUnique A B := support_unique _
  have hδ := sub_nonneg.mpr (sp_le_two hu)
  let v:=(2:ℝ)^(2*m)
  have hv : 0<v := by positivity
  have H : 2/(1+1/v)≤SP A B := block_product m hm
  have upper : 2-SP A B≤(2:ℝ)^(1-2*(m:ℝ)) := by
    have ha : 2/(1+1/v)=2*v/(1+v) := by field_simp; ring
    rw [ha] at H
    have h1 : 2-SP A B≤2/(1+v) := by
      have he:= (div_le_iff₀ (by positivity : 0<1+v)).mp H
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [he]
    apply h1.trans
    have hr : (2:ℝ)^(1-2*(m:ℝ))=2/v := by
      rw [Real.rpow_sub (by norm_num),Real.rpow_one]
      dsimp [v]; norm_cast
    rw [hr]; exact div_le_div_of_nonneg_left (by norm_num) hv (by linarith)
  have hpow := Real.rpow_le_rpow hδ upper (show 0≤β by linarith)
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (1-2*(m:ℝ))] at hpow
  obtain ⟨hA,hB⟩:=block_infinite m hm
  refine ⟨A,B,hA,hB,hu,?_⟩
  calc C*(2-SP A B)^β≤C'*(2-SP A B)^β := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hδ _)
       _ ≤ C'*2^(β*(1-2*(m:ℝ))) := mul_le_mul_of_nonneg_left hpow (by dsimp [C']; positivity)
       _ < _ := hbad.trans_le (block_minimum m hm)

/-- Theorem 3, the universal inequality and the failure of every larger exponent even for
infinite A,B. This does not assert sharpness of the numerical constant five. -/
theorem sharp_fourth_root_law :
    (∀ A B : Set ℕ, A.Infinite → B.Infinite → PairUnique A B →
      IN A B≤5*(2-SP A B)^(1/4:ℝ)) ∧
    ∀ β : ℝ, 1/4<β → ∀ C : ℝ, ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ PairUnique A B ∧
      C*(2-SP A B)^β<IN A B :=
  ⟨fun _ _ _ _ h => fourth_root_upper h, fun _ h C => larger_exponent_fails h C⟩

end UniqueSums.Extremal
