module
public import Patience.ButsonMinorPointAPPrefixGeom
public import Patience.ButsonMinorPointAPAnchor

/-! # Harper true local-anchor prefix
The original N controls y, α and the harmless log factor. The
comparison anchor remains an independent true smooth-count
cutoff, finally specialized to the right cutoff Y. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The source progression bound on actual prefixes, with the first
qy terms costed separately and each later dyadic interval consuming
only a scale-specific actual Ψ comparison. -/
theorem minorAPPrefix_polylog_at_anchor_of_scales {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y a q J K₀ : ℕ) (A : ℝ), 0<K₀ → 0<q → 0≤A →
        (Y:ℝ)<(2:ℝ)^J*((q:ℝ)*y) → minorAPPrefixScales K₀ J y α A →
        ((minorSmoothProgression Y y 0 Y a q).card:ℝ) ≤
          y+1 + ∑ j ∈ range J,
            (C*A)*((friables K₀ y).card:ℝ)*(((2:ℝ)^j*y)/(K₀:ℝ))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hAP⟩ := minorSmoothProgression_polylog_all_at_anchor_of_scale hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hAP,saddleCutoff_admissible hk]
    with N hAP hy
  dsimp only at hAP ⊢
  intro Y a q J K₀ A hK₀ hq hA hY hscale
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hy0 : 0<y := by linarith [hy.1]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hN0 : (0:ℝ)<K₀ := by exact_mod_cast hK₀
  have hqy : 0<(q:ℝ)*y := mul_pos hq0 hy0
  refine (minorAPPrefix_card_le_dyadic Y a q J hq hy0 hY).trans ?_
  rw [Nat.cast_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j hj
  let Z := (2:ℝ)^j*((q:ℝ)*y)
  have hs : (q:ℝ)*y≤Z := le_mul_of_one_le_left hqy.le (one_le_pow₀ (by norm_num))
  have heT : Z/((q:ℝ)*y)=(2:ℝ)^j := by dsimp [Z]; field_simp [hqy.ne']
  have heN : Z/((q:ℝ)*(K₀:ℝ))=((2:ℝ)^j*y)/(K₀:ℝ) := by dsimp [Z]; field_simp
  have hS := hscale j hj
  unfold minorAPCountScaleAt at hS
  dsimp [y] at heT
  have h := hAP Y a q K₀ Z Z A hK₀ hq hA hs le_rfl (by simpa only [heT] using hS)
  simpa only [heN] using h


/-- Conditional prefix form of Harper Proposition 1's inner count:
initial y+1 slots and a single power of the actual right cutoff,
with explicit finite Ψ-scale hypotheses. -/
theorem minorAPPrefix_polylog_at_anchor_of_scales_geom {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y a q J K₀ : ℕ) (A : ℝ), 0<K₀ → 0<q → 0≤A →
        (Y:ℝ)<(2:ℝ)^J*((q:ℝ)*y) →
        (J=0 ∨ (2:ℝ)^J*((q:ℝ)*y)≤2*(Y:ℝ)) →
        minorAPPrefixScales K₀ J y α A →
        ((minorSmoothProgression Y y 0 Y a q).card:ℝ) ≤
          y+1 + (C*A)*((friables K₀ y).card:ℝ)*((Y:ℝ)/((q:ℝ)*(K₀:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_at_anchor_of_scales (by omega : 2≤κ)
  let c := 2/((2:ℝ)^((1:ℝ)/2)-1)
  have hc : 0<c := div_pos (by norm_num) (sub_pos.mpr (one_lt_rpow (by norm_num) (by norm_num)))
  refine ⟨D*c,mul_pos hD hc,?_⟩
  have hk : 0<κ := by omega
  have hk3 : (3:ℝ)≤κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have ha : (1:ℝ)/2<1-1/(κ:ℝ) := by
    have hh := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1:ℝ)/2*κ by linarith)
    linarith
  have hb : 1-1/(κ:ℝ)<1-1/(2*(κ:ℝ)) := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) hk0).2
      (show (κ:ℝ)<2*κ by linarith)
    linarith
  have hb0 : 0<1-1/(2*(κ:ℝ)) := by linarith
  have hb1 : 1-1/(2*(κ:ℝ))<1 := by
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<2*(κ:ℝ))]
  filter_upwards [hpref,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_lower_test hk (by norm_num : (0:ℝ)<1/2) ha,
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb] with N hpref hy hN hlo hup
  dsimp only at hpref ⊢
  intro Y a q J K₀ A hK₀ hq hA hY hlast hs
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let T := y/(K₀:ℝ)
  let W := (Y:ℝ)/((q:ℝ)*(K₀:ℝ))
  have hy0 : 0<y := by linarith [hy.1]
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 : (0:ℝ)<K₀ := by exact_mod_cast hK₀
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hT : 0<T := by dsimp [T]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  have hlast' : J=0 ∨ (2:ℝ)^J*T≤2*W := by
    refine hlast.imp_right ?_
    intro hh
    have hd := div_le_div_of_nonneg_right hh (mul_pos hq0 hN0).le
    have he : (2:ℝ)^J*((q:ℝ)*y)/((q:ℝ)*(K₀:ℝ))=(2:ℝ)^J*T := by dsimp [T]; field_simp
    have he' : 2*(Y:ℝ)/((q:ℝ)*(K₀:ℝ))=2*W := by dsimp [W]; ring
    rwa [he,he'] at hd
  have hg := minorAPPrefix_dyadic_weight_le hW hT hlo (hup.trans hb1.le) hlast'
  have h := hpref Y a q J K₀ A hK₀ hq hA hY hs
  refine h.trans ?_
  apply add_le_add_right
  change (∑ j ∈ range J, D*A*((friables K₀ y).card:ℝ)*(((2:ℝ)^j*y)/(K₀:ℝ))^α*log (N:ℝ)) ≤ _
  have he (j : ℕ) : ((2:ℝ)^j*y)/(K₀:ℝ)=(2:ℝ)^j*T := by dsimp [T]; ring
  simp only [he,← Finset.sum_mul,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
    (log_nonneg hN1.le)).trans_eq (by ring)


end
end Patience.Sharp
