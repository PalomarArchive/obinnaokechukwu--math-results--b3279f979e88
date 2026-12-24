module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-! # Drappeau–Shao's prime-power weights

The four branches are defined immediately after Proposition 8.2 on p. 290
of the published version; the density is Definition 8.3, equation (8.2).
The pointwise lower bound is used in the proof of Proposition 8.4.
This file does not assert an Euler product or a representation asymptotic. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- The exponent of the gcd of the residue and the prime-power modulus. -/
def localExponent (p m : ℕ) (b : ZMod (p^m)) : ℕ :=
  (Nat.gcd b.val (p^m)).factorization p

theorem localExponent_spec {p m : ℕ} (hp : p.Prime) (b : ZMod (p^m)) :
    localExponent p m b ≤ m ∧ Nat.gcd b.val (p^m) = p^(localExponent p m b) := by
  obtain ⟨v,hv,hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right b.val (p^m))
  have he : localExponent p m b = v := by
    simp [localExponent,hg,Nat.Prime.factorization_pow hp]
  rw [he]
  exact ⟨hv,hg⟩

/-- Exact source weight μ_{p^m}(b) on a residue, with α and the cutoff real. -/
def localSmoothWeight (p m : ℕ) (α y : ℝ) (b : ZMod (p^m)) : ℝ :=
  let v := localExponent p m b
  if y < (p:ℝ) then
    if v = 0 then (Nat.totient (p^m) : ℝ)⁻¹ else 0
  else
    if v < m then
      (Nat.totient (p^m) : ℝ)⁻¹ * (p:ℝ)^((1-α)*(v:ℝ)) * (1-(p:ℝ)^(-α))
    else
      (p:ℝ)^(-α*(m:ℝ))

/-- The ratio comparing a small-prime weight with a uniform residue weight
in the source's Appendix. -/
def localUniformRatio (p : ℕ) (α : ℝ) : ℝ :=
  (1-(p:ℝ)^(-α)) / (1-(p:ℝ)⁻¹)

theorem localUniformRatio_pos {p : ℕ} (hp : p.Prime) {α : ℝ} (hα : 0<α) :
    0 < localUniformRatio p α := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have ht : (p:ℝ)^(-α)<1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  exact div_pos (sub_pos.mpr ht) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))

theorem localUniformRatio_le_one {p : ℕ} (hp : p.Prime) {α : ℝ} (ha : α≤1) :
    localUniformRatio p α ≤ 1 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hpow := rpow_le_rpow_of_exponent_le hp1.le (show (-1:ℝ)≤ -α by linarith)
  rw [rpow_neg_one] at hpow
  exact (div_le_one (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))).mpr (by linarith)

private theorem totient_cast_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0<m) :
    (Nat.totient (p^m):ℝ) = (p:ℝ)^m * (1-(p:ℝ)⁻¹) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le,
    Nat.cast_one, pow_succ]
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp

/-- The pointwise lower bound immediately preceding the comparison with the
classical local densities in the published proof of Proposition 8.4. -/
theorem localSmoothWeight_ge_uniform {p m : ℕ} (hp : p.Prime) (hm : 0<m) {α y : ℝ}
    (hα : 0<α) (ha : α≤1) (hpy : (p:ℝ)≤y) (b : ZMod (p^m)) :
    ((p:ℝ)^m)⁻¹ * localUniformRatio p α ≤ localSmoothWeight p m α y b := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have hrat := localUniformRatio_pos hp hα
  simp only [localSmoothWeight, ite_eq_right (not_lt_of_ge hpy)]
  split_ifs with hv
  · have hpow : 1 ≤ (p:ℝ)^((1-α)*((localExponent p m b):ℝ)) := by
      calc
        1 = (p:ℝ)^(0:ℝ) := (rpow_zero _).symm
        _ ≤ _ := rpow_le_rpow_of_exponent_le hp1.le (mul_nonneg (sub_nonneg.mpr ha) (by positivity))
    rw [totient_cast_prime_pow hp hm,localUniformRatio,mul_inv_rev,div_eq_mul_inv]
    have hden : 0≤(1-(p:ℝ)⁻¹)⁻¹ := (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))).le
    have hc : 0≤1-(p:ℝ)^(-α) := by have := rpow_lt_one_of_one_lt_of_neg hp1 (show -α<0 by linarith); linarith
    calc
      _ = (1-(p:ℝ)⁻¹)⁻¹ * ((p:ℝ)^m)⁻¹ * 1 * (1-(p:ℝ)^(-α)) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((p:ℝ)^m)⁻¹ * 1 := mul_le_mul_of_nonneg_left (localUniformRatio_le_one hp ha) (by positivity)
      _ = (p:ℝ)^(-(m:ℝ)) := by rw [mul_one,rpow_neg hp0.le,rpow_natCast]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hp1.le (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α:=ℝ) m)])

/-- In the small-prime α=1 case the source weight is exactly uniform. -/
theorem localSmoothWeight_alpha_one {p m : ℕ} (hp : p.Prime) (hm : 0<m) {y : ℝ}
    (hpy : (p:ℝ)≤y) (b : ZMod (p^m)) :
    localSmoothWeight p m 1 y b = ((p:ℝ)^m)⁻¹ := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  simp only [localSmoothWeight, ite_eq_right (not_lt_of_ge hpy)]
  split_ifs
  · rw [sub_self,zero_mul,rpow_zero,mul_one,rpow_neg_one,totient_cast_prime_pow hp hm]
    have hne := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne'
    rw [mul_inv_rev,mul_comm (1-(p:ℝ)⁻¹)⁻¹,mul_assoc,inv_mul_cancel₀ hne,mul_one]
  · rw [neg_one_mul,rpow_neg hp0.le,rpow_natCast]

end
end Patience.Sharp
