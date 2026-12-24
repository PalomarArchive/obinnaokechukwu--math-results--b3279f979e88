module
public import Patience.ButsonMinorPointAllScaleCount
public import Patience.ButsonMinorPointForwardScale

/-! # Harper's actual local Ψ comparison from restricted HT

The anchor is any Y in the comparable-log window. Queries range
uniformly down to zero approach and up to a fixed admissible
overshoot. Only genuinely comparable-log points need the true
two-sided HT comparison. The low query reads no such input. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Exact source-form local ratio, at the global saddle exponent,
from two-sided HT comparison on one comparable-log window. -/
theorem minorTrueSmoothCount_local_of_restricted_HT {κ : ℕ} (hκ : 2≤κ)
    {ε G : ℝ} (hε : 0<ε) (hG : 1≤G) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ A B : ℝ, 0≤A → 0≤B →
        (∀ x : ℝ, (N:ℝ)^(ε/2)≤x → x≤N →
          friableCountReal x y≤A*friableSaddleMainModel x y ∧
            friableSaddleMainModel x y≤B*friableCountReal x y) →
        ∀ Y t : ℝ, (N:ℝ)^ε≤Y → Y≤N → 0<t → t≤G*Y → t≤N →
          friableCountReal t y ≤
            C*(A+1)*B*friableCountReal Y y*(t/Y)^(smoothSaddle N y) := by
  obtain ⟨D,hD,hback⟩ := minorTrueSmoothCount_all_scales_of_anchor_model hκ hε
  obtain ⟨F,hF,hforward⟩ := minorTrueSmoothCount_forward_of_model hκ hε hG
  refine ⟨D+F,by positivity,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hback,hforward,eventually_ge_atTop (2:ℕ),saddleCutoff_admissible hk]
    with N hback hforward hN hy
  dsimp only
  intro A B hA hB hm Y t hNY hYN ht htG htN
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hY1 := (one_lt_rpow hN1 hε).trans_le hNY
  have hY0 := zero_lt_one.trans hY1
  have hP : 0≤friableCountReal Y y := by unfold friableCountReal; positivity
  change friableCountReal t y ≤ (D+F)*(A+1)*B*friableCountReal Y y*(t/Y)^α
  by_cases htY : t≤Y
  · have h := hback A B hA hB hm Y t hNY hYN ht htY
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le)
          (by linarith : 0≤A+1)) hB) hP)
        (show 0≤(t/Y)^α by positivity))
  · have hYt := (not_le.mp htY).le
    have hNY' : (N:ℝ)^(ε/2)≤Y :=
      (rpow_le_rpow_of_exponent_le hN1.le (by linarith)).trans hNY
    have hNt' := hNY'.trans hYt
    have h := hforward Y t A B hNY hYt htG htN hA hB (hm t hNt' htN).1 (hm Y hNY' hYN).2
    have hC : F*A≤(D+F)*(A+1) := by
      have hh := mul_nonneg hD.le hA
      nlinarith only [hh,hD.le,hF.le]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) hP)
      (show 0≤(t/Y)^α by positivity))

end
end Patience.Sharp
