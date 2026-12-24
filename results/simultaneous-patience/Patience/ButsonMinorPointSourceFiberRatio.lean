module
public import Patience.ButsonMinorPointAnchorWindow

/-! # Harper source fiber estimates from one actual local Ψ ratio

Both printed local powers now use exactly two actual Ψ(Y,y)
factors. Every accessed ratio is in the checked window up to
16Y; no arbitrary smooth-distribution hypothesis is used. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The actual offzero residue envelope receives the printed source
local coefficient Ψ(Y,y)^2 r^(−α), up to the explicit constants. -/
theorem minorAPResidueEnvelope_of_true_local_ratio {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r : ℕ) [NeZero r] (A : ℝ), 0≤A →
        S⊆friables Y y → y≤(Y:ℝ)/(r:ℝ) → minorTrueRatioAt Y y α A 16 →
        (minorAPResidueEnvelope S Y r y:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)^2*(1/(r:ℝ))^α*log (N:ℝ) := by
  obtain ⟨C,hC,h⟩ := minorAPResidueEnvelope_polylog_at_local_of_scales hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [h,saddleCutoff_admissible hk] with N h hy
  dsimp only
  intro S Y r _ A hA hS hY hRatio
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hy1 : (1:ℝ)≤y := by linarith [hy.1]
  have hy0 : 0<y := zero_lt_one.trans_le hy1
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hYdiv : 0<(Y:ℝ)/r := hy0.trans_le hY
  have hY0 : (0:ℝ)<Y := (div_pos_iff_of_pos_right hr0).1 hYdiv
  have hY16 : (Y:ℝ)/(r:ℝ)≤16*(Y:ℝ) := by
    refine ((div_le_self hY0.le hr1)).trans ?_
    nlinarith only [hY0]
  have hinit := hRatio _ hYdiv hY16
  obtain ⟨J,hJ,hlast⟩ := minorAPPrefix_exists_cover (Y:=(Y:ℝ)) (mul_pos hr0 hy0)
  have hsc := minorAPPrefixScales_of_ratio_at hy1 hr (le_rfl : Y≤Y) (by norm_num) hlast hRatio
  have he : (Y:ℝ)/((r:ℝ)*(Y:ℝ))=1/(r:ℝ) := by field_simp
  have h' := h S Y r J A hA hS hJ hlast hsc hY (by simpa only [div_div,he] using hinit)
  simpa only [he,pow_two, mul_assoc] using h'

/-- The actual centered envelope receives the exact printed local
Y reference, even at the lower edge. No endpoint over 16Y is used. -/
theorem minorAPCloseEnvelope_of_true_local_ratio {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r : ℕ) (V A : ℝ), 0<Y → 0<r → 0≤A →
        S⊆friables Y y → (r:ℝ)*y≤V → V≤4*(Y:ℝ) → minorTrueRatioAt Y y α A 16 →
        (minorAPCloseEnvelope S Y r y V:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)^2*(V/((r:ℝ)*(Y:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨C,hC,h⟩ := minorAPCloseEnvelope_polylog_at_local_of_scales hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [h,saddleCutoff_admissible hk] with N h hy
  dsimp only
  intro S Y r V A hY hr hA hS hs hVY hRatio
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hy1 : (1:ℝ)≤y := by linarith [hy.1]
  have hy0 : 0<y := zero_lt_one.trans_le hy1
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hV : 0<V := (mul_pos hr0 hy0).trans_le hs
  have hY0 : (0:ℝ)<Y := by exact_mod_cast hY
  have hR : V/(r:ℝ)≤16*(Y:ℝ) := by
    refine (div_le_self hV.le hr1).trans (hVY.trans ?_)
    nlinarith only [hY0]
  have hinit := hRatio _ (div_pos hV hr0) hR
  have he : V/(r:ℝ)/(Y:ℝ)=V/((r:ℝ)*(Y:ℝ)) := by rw [div_div]
  have hpref : let Y' := min Y ⌊4*V⌋₊
      ∀ J : ℕ, (Y':ℝ)<(2:ℝ)^J*((r:ℝ)*y) →
        (J=0 ∨ (2:ℝ)^J*((r:ℝ)*y)≤2*(Y':ℝ)) → minorAPPrefixScales Y J y α A := by
    dsimp only
    intro J _ hl
    exact minorAPPrefixScales_of_ratio_at hy1 hr (min_le_left _ _) (by norm_num) hl hRatio
  have hu := minorAPCountScaleAt_center_of_ratio hy1 hr hV hVY (by norm_num) hRatio
  have h' := h S Y r V A hY hr hA hS hs hpref hu (by simpa only [he] using hinit)
  simpa only [pow_two, mul_assoc] using h'

end
end Patience.Sharp
