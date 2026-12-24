module
public import Patience.ButsonMinorMomentDiscrepancyUpper
public import Patience.ButsonAnalyticCircle

/-! Actual friable dyadic-row instance of Harper's upper discrepancy
step, prior to arithmetic control of the row harmonics. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The entire real dyadic friable row M<m≤2M, retaining the exact
friable cutoff and the strict lower endpoint. -/
def momentFriableRow (M : ℕ) (y : ℝ) : Finset ℕ :=
  (friables (2*M) y).filter (fun m : ℕ => M<m)

/-- Harper's near-zero upper count for the actual friable dyadic
row, with the original exponential sums and 1/j weights. -/
theorem momentFriableRow_arc_upper (M J : ℕ) (y θ : ℝ) {δ : ℝ} (hδ : 0≤δ) :
    (((momentFriableRow M y).filter (fun m : ℕ =>
      ‖(((m:ℝ)*θ):UnitAddCircle)‖≤δ)).card:ℝ) ≤
      24*(2*(δ+1/(6*((J+1:ℕ):ℝ)))*(friables (2*M) y).card +
        2*∑ j∈Icc 1 J,
          ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*θ)‖/(π*(j:ℝ))) := by
  have hi := momentArc_count_upper (Nat.succ_pos J) hδ (momentFriableRow M y)
    (fun m => (((m:ℝ)*θ):UnitAddCircle))
  have hI : Ico 1 (J+1) = Icc 1 J := by
    ext j
    simp only [mem_Ico,mem_Icc]
    omega
  have he (j m : ℕ) :
      AddCircle.fourier (j:ℤ) (((m:ℝ)*θ):UnitAddCircle) =
        smoothCircleChar (((j*m:ℕ):ℝ)*θ) := by
    rw [AddCircle.fourier_coe_apply,smoothCircleChar]
    push_cast
    ring_nf
  rw [hI] at hi
  simp_rw [he] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num))
  have hM : ((momentFriableRow M y).card:ℝ) ≤ (friables (2*M) y).card := by
    exact_mod_cast Finset.card_filter_le _ _
  exact mul_le_mul_of_nonneg_left hM (by positivity)

end
end Patience.Sharp
