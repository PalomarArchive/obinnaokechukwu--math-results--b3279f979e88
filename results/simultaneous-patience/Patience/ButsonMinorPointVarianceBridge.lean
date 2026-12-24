module
public import Patience.ButsonMinorPointVariance
public import Patience.ButsonMajorPerronKernel

/-! # Shared real variance for the saddle and Perron models

The two independently translated expressions for the paper's
σ₂ are definitionally the same finite prime sum. The quantitative
polylogarithmic estimate therefore applies to the actual complex
log curvature at the real saddle via its checked real identity. -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology
noncomputable section

theorem smoothPerronRealVariance_eq_friableSaddleVariance (y s : ℝ) :
    smoothPerronRealVariance y s = friableSaddleVariance y s := rfl

theorem smoothPerronRealVariance_polylog {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let s := smoothSaddle N y
      log (N:ℝ)*log y/4 ≤ smoothPerronRealVariance y s ∧
        smoothPerronRealVariance y s ≤ C*log (N:ℝ)*log y := by
  simpa only [smoothPerronRealVariance_eq_friableSaddleVariance] using
    friableSaddleVariance_polylog hκ

end
end Patience.Sharp
