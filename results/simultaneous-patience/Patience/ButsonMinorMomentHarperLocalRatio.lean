module
public import Patience.ButsonMinorPointActualRatio

/-! Actual Harper §4 comparison at a local summation scale W with
the global cutoff and saddle kept fixed. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- The true ratio from any large local scale W to its smaller
queries uses the same global saddle and cutoff as the outer wave. -/
theorem minorTrueRatio_local_original_polylog_actual {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ W : ℕ, (X:ℝ)^((1:ℝ)/2)≤W → W≤X → minorTrueRatioAt W y α C 1 := by
  obtain ⟨D,hD,hR⟩ := minorTrueSmoothCount_local_of_restricted_HT
    (by omega : 2≤κ) (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)≤1 by norm_num)
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [hR,friableCountReal_polylog_comparable hκ
    (show (0:ℝ)<1/4 by norm_num) (show (1:ℝ)/4≤1 by norm_num)] with X hR hHT
  dsimp only
  intro W hW hWX t ht htW
  have hWX' : (W:ℝ)≤X := by exact_mod_cast hWX
  have htW' : t≤(W:ℝ) := by simpa only [one_mul] using htW
  have hHT' : ∀ x : ℝ, (X:ℝ)^((1:ℝ)/2/2)≤x → x≤X →
      friableCountReal x (saddleCutoff κ X)≤2*friableSaddleMainModel x (saddleCutoff κ X) ∧
        friableSaddleMainModel x (saddleCutoff κ X)≤2*friableCountReal x (saddleCutoff κ X) := by
    intro x hx hxX
    exact hHT x (by convert hx using 1; norm_num) hxX
  have h := hR 2 2 (by norm_num) (by norm_num) hHT' W t hW hWX' ht htW (htW'.trans hWX')
  unfold friableCountReal at h
  rw [Nat.floor_natCast] at h
  exact h.trans_eq (by ring)

end
end Patience.Sharp
