module
public import Patience.ButsonMinorPointCharacterRealGap
public import Patience.ButsonAnalyticSaddle
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # Fixed-polylogarithmic exclusion from a genuine primitive real gap

This is the actual exceptional-exclusion interface, not a proof of the
primitive real gap. Increasing κ is permitted in the paper's eventual
three-friable representation theorem.
-/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology
noncomputable section

/-- At the actual cutoff y=log(N)^κ, a genuine primitive gap c/log q
eliminates the source exceptional real interval for all order-two
nonprincipal characters with modulus at most log(N)^H, provided
M·H<c·κ. No contour estimate follows from this theorem alone. -/
theorem smoothCharacter_polylog_no_exceptional_of_primitive_gap {c M : ℝ}
    (hM : 0≤M)
    (hGap : ∀ (r : ℕ) [NeZero r], 3≤r → ∀ ψ : DirichletCharacter ℂ r,
      ψ.IsPrimitive → ψ≠1 → (∀ z : ZMod r, (ψ z).im=0) →
      ∀ β : ℝ, 0<β → β<1 → ψ.LFunction (β:ℂ)=0 → c≤(1-β)*log (r:ℝ))
    {κ H : ℕ} (hκ : 0<κ) (hWidth : M*(H:ℝ)<c*(κ:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
      (m:ℝ)≤(log (N:ℝ))^H → ∀ χ : DirichletCharacter ℂ m, χ≠1 → χ^2=1 →
      ∀ β : ℝ, 1-M/log (saddleCutoff κ N)≤β → β≤1 →
        χ.LFunction (β:ℂ)≠0 := by
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := by
    unfold Y saddleCutoff
    exact (tendsto_pow_atTop hκ.ne').comp hL
  have hLY : Tendsto (fun N => log (Y N)) atTop atTop := tendsto_log_atTop.comp hY
  filter_upwards [hL.eventually_ge_atTop 2,hLY.eventually_ge_atTop (M+1),
    hY.eventually_ge_atTop (2:ℝ)] with N hLN hLYN hy m hm0 hm χ hχ hReal β hNear hβU
  let _ : NeZero m := hm0
  let l := L N
  let y := Y N
  have hl : 1<l := by linarith
  have hlogl : 0<log l := log_pos hl
  have hlogy : 0<log y := by linarith
  have hylog : log y=(κ:ℝ)*log l := by unfold y Y saddleCutoff; rw [log_pow]
  have hMly : M<log y := by linarith
  have hβ₀ : 0<β := (sub_pos.mpr ((div_lt_one hlogy).mpr hMly)).trans_le hNear
  rcases hβU.eq_or_lt with rfl | hβU
  · simpa using DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hcond : (0:ℝ)<χ.conductor := by
    exact_mod_cast Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  have hmod : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : (χ.conductor:ℝ)≤m := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) χ.conductor_dvd_level
  have hLogm : log (m:ℝ)≤(H:ℝ)*log l := by
    have hh := log_le_log hmod hm
    rwa [log_pow] at hh
  have hLogcond := (log_le_log hcond hd).trans hLogm
  have hw : M*log (χ.conductor:ℝ)<c*log y := by
    calc
      _ ≤ M*((H:ℝ)*log l) := mul_le_mul_of_nonneg_left hLogcond hM
      _ = (M*(H:ℝ))*log l := by ring
      _ < (c*(κ:ℝ))*log l := mul_lt_mul_of_pos_right hWidth hlogl
      _ = _ := by rw [hylog]; ring
  exact smoothCharacter_excludes_real_interval_of_gap χ (by linarith : 1<y)
    (fun β hβ hβ₁ hz => smoothCharacter_real_gap_of_primitive hGap χ hχ hReal hβ hβ₁ hz)
    hw hβ₀ hβU hNear

end
end Patience.Sharp
