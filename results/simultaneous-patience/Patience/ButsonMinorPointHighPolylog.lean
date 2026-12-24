module
public import Patience.ButsonMinorPointMediumHeight

/-! # Degree-one completed minor arcs at high polylog height
On the medium source range covered by a reduced approximant,
the harmless fixed polylog loss is absorbed by the relative
height saving. This does not cover arcs outside the broader
source major set. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

private theorem minorHarper_log_absorb {x H : ℝ} (κ : ℕ)
    (hx : 1≤x) (hH : x^(8*(3*κ+2))≤H) :
    (x^κ)^3*x^2*H^(-(1:ℝ)/4) ≤ H^(-(1:ℝ)/8) := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hH0 := (pow_pos hx0 _).trans_le hH
  have h := rpow_le_rpow (pow_nonneg hx0.le _) hH (by norm_num : (0:ℝ)≤1/8)
  have he : (x^(8*(3*κ+2)))^((1:ℝ)/8)=(x^κ)^3*x^2 := by
    rw [← rpow_natCast,← rpow_mul hx0.le,← pow_mul,← pow_add,mul_comm κ 3]
    rw [← rpow_natCast]
    congr 1
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [he] at h
  exact (mul_le_mul_of_nonneg_right h (rpow_nonneg hH0.le _)).trans_eq (by
    rw [← rpow_add hH0]
    norm_num)

/-- The true minor wave on the broad source major arcs has a
uniform Ψ-relative high-polylog saving for every fixed κ≥8. -/
theorem smoothCircleWave_mediumMinor_polylog_saving {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Q θ : ℝ, (log (X:ℝ))^(8*(3*κ+2))≤Q →
        θ∈smoothMinorArcs true X Q → θ∈smoothMajorArcs true X ((X:ℝ)^((1:ℝ)/10)) →
        ‖smoothCircleWave X (saddleCutoff κ X) θ‖ ≤
          C*((friables X (saddleCutoff κ X)).card:ℝ)*Q^(-(1:ℝ)/8) := by
  obtain ⟨C,hC,hmain⟩ := smoothCircleWave_mediumHeight_polylog hκ
  refine ⟨C,hC,?_⟩
  have hl : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmain,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hmain hlog hX
  intro Q θ hQ hm hb
  obtain ⟨q,a,hq,_,ha,hlo,hhi⟩ := minorApproxHeight_window (by omega : 0<X) hm hb
  let δ := θ-(a:ℝ)/(q:ℝ)
  let H := (q:ℝ)*(1+|δ*(X:ℝ)|)
  have hX0 : (0:ℝ)≤X := by positivity
  have hH : H=minorApproxHeight X a q θ := by
    dsimp [H,minorApproxHeight,δ]
    rw [abs_mul,abs_of_nonneg hX0]
  have hQ0 : 0<Q := (pow_pos (zero_lt_one.trans_le hlog) _).trans_le hQ
  have hH0 : 0<H := hQ0.trans (by simpa only [hH] using hlo)
  have hHi : H≤2*(X:ℝ)^((1:ℝ)/10) := hH.trans_le hhi
  have hmain' := hmain a q δ hq ha hHi
  have ht : (a:ℝ)/(q:ℝ)+δ=θ := by dsimp [δ]; ring
  rw [ht] at hmain'
  change ‖smoothCircleWave X (saddleCutoff κ X) θ‖ ≤
    C*((friables X (saddleCutoff κ X)).card:ℝ)*(saddleCutoff κ X)^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4) at hmain'
  have hQH : Q≤H := hlo.le.trans_eq hH.symm
  have hs := minorHarper_log_absorb κ hlog (hQ.trans hQH)
  unfold saddleCutoff at hmain' ⊢
  calc
    _ ≤ _ := hmain'
    _ = (C*((friables X (log (X:ℝ)^κ)).card:ℝ))*((log (X:ℝ)^κ)^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans (rpow_le_rpow_of_nonpos hQ0
      hQH (by norm_num))) (by positivity)

end
end Patience.Sharp
