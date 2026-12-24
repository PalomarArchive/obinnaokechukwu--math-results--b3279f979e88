module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Source primitive reduction for real exceptional zeros

No quantitative real-zero theorem is assumed unconditionally here.
This module transfers a genuine primitive bound to every imprimitive
real nonprincipal character and states the exact logarithmic test that
would remove the exceptional real interval in Drappeau–Shao §3.2.
-/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

private theorem character_primitive_ne_one {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ≠1) : χ.primitiveCharacter≠1 := by
  intro h
  exact hχ (by rw [← χ.changeLevel_primitiveCharacter,h,DirichletCharacter.changeLevel_one])

private theorem character_level_two_eq_one (χ : DirichletCharacter ℂ 2) : χ=1 := by
  have hc : Fintype.card (ZMod 2)ˣ = 1 := by rw [ZMod.card_units_eq_totient]; decide
  let _ : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp hc.le
  ext u
  rw [Subsingleton.elim u (1:(ZMod 2)ˣ)]
  simp

private theorem character_level_ge_three {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ≠1) : 3≤m := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra! hn
  have h : m=1 ∨ m=2 := by omega
  rcases h with rfl | rfl
  · exact hχ (DirichletCharacter.level_one χ)
  · exact hχ (character_level_two_eq_one χ)

private theorem character_primitive_order_two {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ^2=1) : χ.primitiveCharacter^2=1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_pow,χ.changeLevel_primitiveCharacter,hχ,map_one]

private theorem character_order_two_real {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : χ^2=1) (a : ZMod m) : (χ a).im=0 := by
  by_cases ha : IsUnit a
  · have hp : (χ a)^2=(1:ℂ)^2 := by
      rw [← MulChar.pow_apply' χ two_ne_zero,hχ,MulChar.one_apply ha,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with h | h <;> simp [h]
  · simp [χ.map_nonunit ha]

/-- Positive-half-plane zeros of a nonprincipal character are exactly
the zeros of its inducing primitive character. Every omitted Euler
factor has modulus-separated denominator and cannot create any zero. -/
theorem smoothCharacter_LFunction_eq_zero_iff_primitive {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) :
    haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    χ.LFunction s=0 ↔ χ.primitiveCharacter.LFunction s=0 := by
  let _ : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  let ψ := χ.primitiveCharacter
  have hp : ψ≠1 := character_primitive_ne_one hχ
  have hFac := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ
    (s:=s) (Or.inl hp)
  change (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter).LFunction s =
    ψ.LFunction s*∏ p ∈ m.primeFactors,(1-ψ p*(p:ℂ)^(-s)) at hFac
  rw [χ.changeLevel_primitiveCharacter] at hFac
  have hP : (∏ p ∈ m.primeFactors,(1-ψ p*(p:ℂ)^(-s)))≠0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hn : ‖(p:ℂ)^(-s)‖<1 := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
        (show (0:ℝ)<p by exact_mod_cast hpr.pos),Complex.neg_re]
      exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_neg_of_pos hs)
    have hlt : ‖ψ p*(p:ℂ)^(-s)‖<1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans_lt hn
    intro h
    rw [← (sub_eq_zero.mp h),norm_one] at hlt
    exact (lt_irrefl _) hlt
  rw [hFac,mul_eq_zero]
  exact or_iff_left hP

/-- A genuine uniform primitive real-zero gap would yield the matching
gap for every real nonprincipal character at its actual conductor. -/
theorem smoothCharacter_real_gap_of_primitive {c : ℝ}
    (hGap : ∀ (r : ℕ) [NeZero r], 3≤r → ∀ ψ : DirichletCharacter ℂ r,
      ψ.IsPrimitive → ψ≠1 → (∀ z : ZMod r, (ψ z).im=0) →
      ∀ β : ℝ, 0<β → β<1 → ψ.LFunction (β:ℂ)=0 → c≤(1-β)*log (r:ℝ))
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ≠1) (hReal : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) (hZ : χ.LFunction (β:ℂ)=0) :
    c≤(1-β)*log (χ.conductor:ℝ) := by
  let _ : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hp := character_primitive_ne_one hχ
  exact hGap χ.conductor (character_level_ge_three hp) χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive hp (character_order_two_real (character_primitive_order_two hReal))
    β hβ hβ₁ ((smoothCharacter_LFunction_eq_zero_iff_primitive χ hχ
      (by simpa only [Complex.ofReal_re] using hβ)).mp hZ)

/-- Exact source interval exclusion given a genuine conductor gap.
If q≤yⁿ, then a primitive gap c with nM<c is sufficient; the stated
inequality keeps the true conductor rather than a surrogate. -/
theorem smoothCharacter_excludes_real_interval_of_gap {c M y : ℝ}
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hy : 1<y)
    (hgap : ∀ β : ℝ, 0<β → β<1 → χ.LFunction (β:ℂ)=0 →
      c≤(1-β)*log (χ.conductor:ℝ))
    (hW : M*log (χ.conductor:ℝ)<c*log y)
    {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) (hNear : 1-M/log y≤β) :
    χ.LFunction (β:ℂ)≠0 := by
  have hyL : 0<log y := log_pos hy
  have hr : (1:ℝ)≤χ.conductor := by
    exact_mod_cast Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  have hR : 0≤log (χ.conductor:ℝ) := log_nonneg hr
  intro h
  have hA := (le_div_iff₀ hyL).mp (show 1-β≤M/log y by linarith)
  have hB := hgap β hβ hβ₁ h
  have hAB := mul_le_mul_of_nonneg_right hA hR
  have hBC := mul_le_mul_of_nonneg_right hB hyL.le
  nlinarith only [hAB,hBC,hW]

end
end Patience.Sharp
