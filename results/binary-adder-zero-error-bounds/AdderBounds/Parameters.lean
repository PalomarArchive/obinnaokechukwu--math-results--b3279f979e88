module

public import AdderBounds.Binomial
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Strict U_t and distinguished-letter estimate -/

noncomputable section
open Finset Real
namespace AdderBounds.Bin
open AdderBounds.Rank
variable {t j : ℕ}

theorem sizes (ht : 2 ≤ t) :
    0 < leftSize t ∧ leftSize t ≤ rightSize t ∧ leftSize t + rightSize t = t := by
  unfold rightSize leftSize
  omega

theorem delta_bounds (ht : 2 ≤ t) :
    0 < delta t ∧ delta t < h (leftSize t) := by
  obtain ⟨hl,_,e⟩ := sizes ht
  have hlt := strict_h (show rightSize t < t by omega)
  have hp := strict_h hl
  have hz : h 0 = 0 := by simp [h,binMass]
  have hs := subadd (leftSize t) (rightSize t)
  rw [e] at hs
  unfold delta
  constructor <;> linarith

private theorem scale (ht : 2 ≤ t) : 1 < (2:ℝ)^delta t :=
  Real.one_lt_rpow (by norm_num) (delta_bounds ht).1

theorem u_pos (ht : 2 ≤ t) (hj : leftSize t ≤ j) : 0 < u t j := by
  apply logb_pos (by norm_num)
  rw [one_lt_div (sub_pos.mpr (scale ht))]
  have hw := lt_of_lt_of_le ((delta_bounds ht).2.trans_le (strict_h.monotone hj)) (h_bound j)
  have hlt : (2:ℝ)^delta t < (j:ℝ)+1 :=
    (lt_logb_iff_rpow_lt (by norm_num : 1 < (2:ℝ)) (by positivity)).mp hw
  linarith

theorem eta_pos (ht : 2 ≤ t) : 0 < eta t :=
  div_pos (mul_pos (cStar_pos ht) (sub_pos.mpr (delta_bounds ht).2))
    (mul_pos (u_pos ht le_rfl) (u_pos ht (sizes ht).2.1))

theorem strict_upper (ht : 2 ≤ t) : upper t < h t :=
  sub_lt_self _ (div_pos (mul_pos (eta_pos ht) (delta_bounds ht).1)
    (add_pos one_pos (eta_pos ht)))

theorem tau_nonneg (P : Law (Letter j)) : 0 ≤ tau P := by
  rw [← off_mean]
  have hh := P.le (fun a => P.le (fun b => show 0 ≤ off a b from
    ite_nonneg le_rfl zero_le_one))
  simpa only [Law.const] using hh

private theorem at_letter (ht : 2 ≤ t) (hj : 0 < j) (P : Law (Letter j)) (a : Letter j) :
    P.entropy ≤ delta t + u t j * P.mean (off a) := by
  let z := (2:ℝ)^delta t
  let r := (z-1)/j
  let q (b : Letter j) := (r + if a=b then 1-r else 0)/z
  have hz : 1 < z := scale ht
  have hz₀ : 0 < z := zero_lt_one.trans hz
  have hr : 0 < r := div_pos (sub_pos.mpr hz) (by positivity)
  have hq (b : Letter j) : 0 < q b := by
    unfold q
    split <;> simp only [add_sub_cancel,add_zero] <;> exact div_pos (by linarith) hz₀
  have hq' : ∑ b, q b = 1 := by
    unfold q
    rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
    simp only [sum_ite_eq,mem_univ,↓reduceIte,Letter,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    unfold r
    field_simp
    ring
  have hu : logb 2 r = -u t j := by
    rw [u,show r = ((j:ℝ)/(z-1))⁻¹ by simp [r],logb_inv]
  have hl (b : Letter j) : logb 2 (q b) = -(delta t + u t j * off a b) := by
    have hlog : logb 2 z = delta t := logb_rpow (by norm_num) (by norm_num)
    unfold q off
    by_cases h : a=b
    · simp only [h,↓reduceIte,add_sub_cancel,mul_zero,add_zero]
      rw [logb_div one_ne_zero hz₀.ne',logb_one,hlog,zero_sub]
    · simp only [h,↓reduceIte,add_zero,mul_one]
      rw [logb_div hr.ne' hz₀.ne',hlog,hu]
      ring
  have e := cross_entropy P.p q id P.nonneg hq P.total hq' Function.injective_id.injOn
  change P.mean (fun b => -logb 2 (P.p b) + logb 2 (q b)) ≤ 0 at e
  simp only [hl,Law.add,Law.neg,Law.const,Law.smul] at e
  unfold Law.entropy
  rw [Law.neg]
  linarith

theorem tie (ht : 2 ≤ t) (hj : 0 < j) (P : Law (Letter j)) :
    P.entropy ≤ delta t + u t j * tau P := by
  have e := P.le (at_letter ht hj P)
  rwa [Law.const,Law.add,Law.const,Law.smul,off_mean] at e

end AdderBounds.Bin
