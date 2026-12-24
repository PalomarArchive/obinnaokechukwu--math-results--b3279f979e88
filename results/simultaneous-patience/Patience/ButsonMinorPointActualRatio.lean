module
public import Patience.ButsonMinorPointAnchorWindow
public import Patience.ButsonMajorPerronPolylogCount

/-! # Unconditional actual Ψ scale comparisons for Harper's fixed cutoff
The genuine restricted HT count comparison now discharges the
local ratio transfer. The far small arguments never require an
HT model at those arguments. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Actual smooth counts on every required local ratio endpoint.
Constants are uniform, with original global saddle and local anchor. -/
theorem minorTrueRatioAt_polylog_actual {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ Y : ℕ, (N:ℝ)^((1:ℝ)/2)≤Y → 16*(Y:ℝ)≤N → minorTrueRatioAt Y y α C 16 := by
  obtain ⟨D,hD,hR⟩ := minorTrueSmoothCount_local_of_restricted_HT
    (by omega : 2≤κ) (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)≤16 by norm_num)
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [hR,friableCountReal_polylog_comparable hκ
    (show (0:ℝ)<1/4 by norm_num) (show (1:ℝ)/4≤1 by norm_num)] with N hR hHT
  dsimp only
  intro Y hY hYN t ht htY
  have hYN' : (Y:ℝ)≤N := by
    have h0 : (0:ℝ)≤Y := by positivity
    linarith
  have htN : t≤N := htY.trans hYN
  have hHT' : ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2/2)≤x → x≤N →
      friableCountReal x (saddleCutoff κ N)≤2*friableSaddleMainModel x (saddleCutoff κ N) ∧
        friableSaddleMainModel x (saddleCutoff κ N)≤2*friableCountReal x (saddleCutoff κ N) := by
    intro x hx hxN
    exact hHT x (by convert hx using 1; norm_num) hxN
  have h := hR 2 2 (by norm_num) (by norm_num) hHT' Y t hY hYN' ht htY htN
  unfold friableCountReal at h
  rw [Nat.floor_natCast] at h
  exact h.trans_eq (by ring)

/-- Also at the original argument X, every positive smaller query
has the true ratio (this covers the actual low-factor error and
the local right-cutoff counts). -/
theorem minorTrueRatio_original_polylog_actual {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      minorTrueRatioAt X y α C 1 := by
  obtain ⟨D,hD,hR⟩ := minorTrueSmoothCount_local_of_restricted_HT
    (by omega : 2≤κ) (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)≤1 by norm_num)
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [hR,friableCountReal_polylog_comparable hκ
    (show (0:ℝ)<1/4 by norm_num) (show (1:ℝ)/4≤1 by norm_num),
    eventually_ge_atTop (1:ℕ)] with X hR hHT hX
  dsimp only
  intro t ht htX
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hY : (X:ℝ)^((1:ℝ)/2) ≤ X :=
    (rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1:ℝ)/2≤1)).trans_eq (rpow_one _)
  have htX' : t≤X := by simpa using htX
  have hHT' : ∀ x : ℝ, (X:ℝ)^((1:ℝ)/2/2)≤x → x≤X →
      friableCountReal x (saddleCutoff κ X)≤2*friableSaddleMainModel x (saddleCutoff κ X) ∧
        friableSaddleMainModel x (saddleCutoff κ X)≤2*friableCountReal x (saddleCutoff κ X) := by
    intro x hx hxX
    exact hHT x (by convert hx using 1; norm_num) hxX
  have h := hR 2 2 (by norm_num) (by norm_num) hHT' X t hY le_rfl ht htX htX'
  unfold friableCountReal at h
  rw [Nat.floor_natCast] at h
  exact h.trans_eq (by ring)

end
end Patience.Sharp
