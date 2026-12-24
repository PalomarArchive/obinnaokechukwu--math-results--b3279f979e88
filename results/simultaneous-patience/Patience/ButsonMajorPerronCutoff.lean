module
public import Patience.ButsonMajorPerronDamping
public import Patience.ButsonMinorPointVarianceBridge

/-! # The central cutoff in Drappeau–Shao Proposition 4.5

At the source cutoff `T₀ = 1 / (u^(1/3) log y)`, the Gaussian decay
from Hildebrand–Tenenbaum alone saves `exp(-c u^(1/3))`, uniformly
through the central range ending at `1/log y`. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
noncomputable section

/-- The source cutoff for the central Taylor calculation. -/
def smoothPerronCentralCutoff (x y : ℝ) : ℝ :=
  ((log x / log y) ^ (1/3 : ℝ) * log y)⁻¹

private theorem cutoff_variance_lower {x y τ v : ℝ} (hx : 1<x) (hy : 1<y)
    (hv : log x*log y/4 ≤ v) (ht : smoothPerronCentralCutoff x y ≤ |τ|) :
    (log x/log y)^(1/3:ℝ)/4 ≤ τ^2*v := by
  let l := log y
  let u := log x/l
  let r := u^(1/3:ℝ)
  have hl : 0<l := log_pos hy
  have hu : 0<u := div_pos (log_pos hx) hl
  have hr : 0<r := rpow_pos_of_pos hu _
  have hru : r^3 = u := by
    have h : (1/3:ℝ)*3 = 1 := by norm_num
    simp only [r, ← rpow_natCast, ← rpow_mul hu.le, Nat.cast_ofNat, h, rpow_one]
  have hux : u*l = log x := div_mul_cancel₀ _ hl.ne'
  have ht' : 1 ≤ |τ| *(r*l) := by
    change (r*l)⁻¹ ≤ |τ| at ht
    exact (div_le_iff₀ (mul_pos hr hl)).mp (by simpa only [one_div] using ht)
  have ht2 : 1 ≤ (|τ| *(r*l))^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht' 2
  change r/4 ≤ τ^2*v
  calc
    r/4 = 1*(r/4) := by ring
    _ ≤ (|τ| *(r*l))^2*(r/4) := mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ = τ^2*(log x*log y/4) := by
      rw [mul_pow, sq_abs, mul_pow, ← hux, ← hru]
      change τ^2 * (r^2 * l^2) * (r/4) = τ^2 * (r^3 * l * l/4)
      ring
    _ ≤ τ^2*v := mul_le_mul_of_nonneg_left hv (sq_nonneg _)

/-- With the source variance lower bound, the actual Euler product is
exponentially attenuated on the outer part of the central segment. -/
theorem smoothPerronEuler_outer_central {x y a b τ : ℝ}
    (hx : 1<x) (hy : 2≤y) (hb : 0<b) (hba : b≤a)
    (hv : log x*log y/4 ≤ smoothPerronRealVariance y a)
    (hτ₀ : smoothPerronCentralCutoff x y ≤ |τ|) (hτ₁ : |τ| *log y ≤ 1) :
    ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤
      friableRealZeta y a * Real.exp
        (-(2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2))*((log x/log y)^(1/3:ℝ)/4)) := by
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  have hc : 0≤c := by unfold c; positivity
  refine (smoothPerronEuler_central_damping hb hba hy hτ₁).trans ?_
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (friableRealZeta_pos y (hb.trans_le hba)).le
  have h := mul_le_mul_of_nonneg_left
    (cutoff_variance_lower hx (by linarith) hv hτ₀) hc
  change -c*τ^2*smoothPerronRealVariance y a ≤ -c*((log x/log y)^(1/3:ℝ)/4)
  calc
    _ = -(c * (τ^2 * smoothPerronRealVariance y a)) := by ring
    _ ≤ -(c * ((log x/log y)^(1/3:ℝ)/4)) := neg_le_neg h
    _ = _ := by ring

/-- In the actual polylog saddle regime the variance input is a theorem. -/
theorem smoothPerronEuler_outer_central_polylog {κ : ℕ} (hκ : 2≤κ) {b : ℝ} (hb : 0<b) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : ℝ,
      let y := saddleCutoff κ N
      let a := smoothSaddle N y
      b≤a → smoothPerronCentralCutoff N y ≤ |τ| → |τ| *log y ≤ 1 →
      ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤
        friableRealZeta y a * Real.exp
          (-(2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2))*((log N/log y)^(1/3:ℝ)/4)) := by
  obtain ⟨_,_,hv⟩ := smoothPerronRealVariance_polylog hκ
  filter_upwards [hv, saddleCutoff_admissible (by omega : 0<κ),
    eventually_ge_atTop (2:ℕ)] with N hvN hy hN
  intro τ y a hba hτ₀ hτ₁
  exact smoothPerronEuler_outer_central (by exact_mod_cast (show 1<N by omega))
    hy.1 hb hba hvN.1 hτ₀ hτ₁

end
end Patience.Sharp
