module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Fixed-character source cutoff, offset, and exponent arithmetic

This uses the published log-free proof's fixed cutoff technique with
the weaker fixed-character Selberg offset. It neither asserts a
finite sieve inequality nor assumes a zero-density theorem. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- Choosing the detector multiplier sufficiently large absorbs the
entire coarse `1+floor(Q)^5` offset, while keeping the log saving. -/
theorem smoothTZ_fixed_sieve_cutoff_sizing {Q T m η : ℝ}
    (hQ : 4≤Q) (hT : T≤Q) (hη : 0<η) (hm : 1792*η*Real.log Q≤m) :
    let R := (⌊Q⌋₊:ℝ)
    2≤R ∧ Real.log Q/2≤Real.log R ∧
      (1+R^5)*max T 3≤Real.exp (m/(256*η)) := by
  let R := (⌊Q⌋₊:ℝ)
  have hQ₀ : 0<Q := by linarith
  have hR : R≤Q := Nat.floor_le hQ₀.le
  have hR' : Q/2≤R := by
    have h := Nat.lt_floor_add_one Q
    change Q<R+1 at h
    linarith
  have hR₂ : 2≤R := by linarith
  have hR₀ : 0<R := by linarith
  have hM : max T 3≤Q := max_le hT (by linarith)
  have hM₀ : (0:ℝ)≤max T 3 := (by norm_num : (0:ℝ)≤3).trans (le_max_right _ _)
  have hRlog : Real.log Q/2≤Real.log R := by
    have h₁ := Real.log_le_log (by positivity : (0:ℝ)<Q/2) hR'
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<4) hQ
    rw [Real.log_div hQ₀.ne' (by norm_num : (2:ℝ)≠0)] at h₁
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow] at h₂
    norm_num at h₂
    linarith
  have hP : 7*Real.log Q≤m/(256*η) := by
    apply (le_div_iff₀ (by positivity : 0<256*η)).mpr
    nlinarith only [hm]
  have hSix : 1+R^5≤Q^6 := by
    have hq₁ : (1:ℝ)≤Q := by linarith
    have hq₅ : 1≤Q^5 := one_le_pow₀ hq₁
    calc
      _ ≤ 1+Q^5 := add_le_add_right (pow_le_pow_left₀ hR₀.le hR 5) 1
      _ ≤ 2*Q^5 := by linarith
      _ ≤ Q*Q^5 := mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)≤Q) (by positivity)
      _ = Q^6 := by ring
  refine ⟨hR₂,hRlog,?_⟩
  calc
    _ ≤ Q^6*Q := mul_le_mul hSix hM hM₀ (by positivity)
    _ = Q^7 := by ring
    _ = Real.exp (7*Real.log Q) := by rw [mul_comm (7:ℝ),← Real.rpow_def_of_pos hQ₀]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr hP

/-- The two logarithmic cutoff endpoints give an absolute cubic
bound on the integrated mean-square coefficient in source §5. -/
theorem smoothTZ_integrated_coefficient_cubic {m η C : ℝ}
    (hm : 1≤m) (hη : 0<η) (hη₁ : η≤1) (hC : 0≤C) :
    let a := m/(256*η)
    let b := 64*m/η
    (b-a)*(C*b*(1+b)) ≤ (2*C)*(64*m/η)^3 := by
  let a := m/(256*η)
  let b := 64*m/η
  have ha : 0≤a := by unfold a; positivity
  have hb : 1≤b := by
    unfold b
    apply (le_div_iff₀ hη).mpr
    linarith
  have hb₀ : 0≤b := by linarith
  change (b-a)*(C*b*(1+b))≤(2*C)*b^3
  have hU : C*b*(1+b)≤2*C*b^2 := by
    have h := mul_le_mul_of_nonneg_left (show 1+b≤2*b by linarith)
      (mul_nonneg hC hb₀)
    nlinarith only [h]
  calc
    _ ≤ b*(2*C*b^2) := mul_le_mul (sub_le_self _ ha) hU (by positivity) hb₀
    _ = _ := by ring

/-- A uniform exponential source gain absorbs every fixed polynomial
factor in the detector order. The final exponent is still log-free. -/
theorem smoothTZ_fixed_density_exponent {Q η K c : ℝ} {m d : ℕ}
    (hQ : 1≤Q) (_hη : 0≤η) (_hK : 0<K) (hc : 0≤c)
    (hm : 0<m) (hmU : (m:ℝ)≤K*(1+η*Real.log Q)) :
    (m:ℝ)^d*Real.exp (c*(m:ℝ))≤
      Real.exp (((d:ℝ)+c)*K)*Q^(((d:ℝ)+c)*K*η) := by
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hQ₀ := zero_lt_one.trans_le hQ
  have hLog : Real.log (m:ℝ)≤m := (Real.log_le_sub_one_of_pos hm₀).trans (by linarith)
  have hmP : (m:ℝ)^d≤Real.exp ((d:ℝ)*(m:ℝ)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hm₀]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm (Real.log (m:ℝ)) (d:ℝ)] using
      mul_le_mul_of_nonneg_left hLog (show 0≤(d:ℝ) by positivity)
  calc
    _ ≤ Real.exp ((d:ℝ)*(m:ℝ))*Real.exp (c*(m:ℝ)) :=
      mul_le_mul_of_nonneg_right hmP (Real.exp_pos _).le
    _ = Real.exp (((d:ℝ)+c)*(m:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (((d:ℝ)+c)*(K*(1+η*Real.log Q))) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hmU (by positivity))
    _ = _ := by
      rw [Real.rpow_def_of_pos hQ₀,← Real.exp_add]
      congr 1
      ring

/-- Exact normalization after the individual zero-count estimate and
the integrated prime mean square are combined. No power of `log Q`
remains: the single log gain consumes the inverse `η` factor. -/
theorem smoothTZ_fixed_density_normalization {Q η L γ K c C D N W : ℝ} {m : ℕ}
    (hQ : 1≤Q) (hη : 0<η) (hγ : 0<γ) (hηL : γ≤η*L)
    (hK : 0<K) (hc : 0≤c) (hC : 0≤C) (hD : 0≤D) (hm : 0<m)
    (hmU : (m:ℝ)≤K*(1+η*Real.log Q))
    (hMean : L*W≤C*((m:ℝ)/η)^3)
    (hCount : N≤D*η^2*(m:ℝ)^2*Real.exp (c*(m:ℝ))*W) :
    N≤(D*C/γ)*Real.exp ((5+c)*K)*Q^((5+c)*K*η) := by
  have hL : 0<L := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hη.le h
    linarith
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hU : W≤C*((m:ℝ)/η)^3/L := (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hMean)
  have hCoef : D*C/(η*L)≤D*C/γ :=
    div_le_div_of_nonneg_left (mul_nonneg hD hC) hγ hηL
  have hE := smoothTZ_fixed_density_exponent (d:=5) hQ hη.le hK hc hm hmU
  norm_num only [Nat.cast_ofNat] at hE
  calc
    _ ≤ D*η^2*(m:ℝ)^2*Real.exp (c*(m:ℝ))*W := hCount
    _ ≤ D*η^2*(m:ℝ)^2*Real.exp (c*(m:ℝ))*(C*((m:ℝ)/η)^3/L) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (D*C/(η*L))*((m:ℝ)^5*Real.exp (c*(m:ℝ))) := by
      field_simp
    _ ≤ (D*C/γ)*((m:ℝ)^5*Real.exp (c*(m:ℝ))) :=
      mul_le_mul_of_nonneg_right hCoef (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring)

end
end Patience.Sharp
end
