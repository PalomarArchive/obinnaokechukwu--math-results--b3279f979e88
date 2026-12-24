module
public import Patience.ButsonMinorPointAPAllResidues
public import Patience.ButsonMinorPointCloseEdge

/-! # Literal applications of Harper's fixed-cutoff short AP estimate

This wraps the true source prefix and centered lower/upper-edge
counts. It applies the relative counting premise only at the actual
dyadic scales, not to an unspecified short-interval bound. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- Only those actual Ψ-scale comparisons used by one AP
application. This is the pending analytic input, not a proved fact. -/
def minorAPCountScaleAt (N : ℕ) (y α A T : ℝ) : Prop :=
  ∀ j ∈ range (⌊log y/log 2⌋₊+1),
    ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ) ≤
      A*((friables N y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(N:ℝ))^α

/-- The finitely stated actual count input for all positive
dyadic intervals above the initial progression range. -/
def minorAPPrefixScales (N J : ℕ) (y α A : ℝ) : Prop :=
  ∀ i ∈ range J, minorAPCountScaleAt N y α A ((2:ℝ)^i)

/-- The source progression bound on actual prefixes, with the first
qy terms costed separately and each later dyadic interval consuming
only a scale-specific actual Ψ comparison. -/
theorem minorAPPrefix_polylog_of_scales {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y a q J : ℕ) (A : ℝ), 0<q → 0≤A →
        (Y:ℝ)<(2:ℝ)^J*((q:ℝ)*y) → minorAPPrefixScales N J y α A →
        ((minorSmoothProgression Y y 0 Y a q).card:ℝ) ≤
          y+1 + ∑ j ∈ range J,
            (C*A)*((friables N y).card:ℝ)*(((2:ℝ)^j*y)/(N:ℝ))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hAP⟩ := minorSmoothProgression_polylog_all_of_scale hκ
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hAP,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hAP hy hN
  dsimp only at hAP ⊢
  intro Y a q J A hq hA hY hscale
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hy0 : 0<y := by linarith [hy.1]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hqy : 0<(q:ℝ)*y := mul_pos hq0 hy0
  refine (minorAPPrefix_card_le_dyadic Y a q J hq hy0 hY).trans ?_
  rw [Nat.cast_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j hj
  let Z := (2:ℝ)^j*((q:ℝ)*y)
  have hs : (q:ℝ)*y≤Z := le_mul_of_one_le_left hqy.le (one_le_pow₀ (by norm_num))
  have heT : Z/((q:ℝ)*y)=(2:ℝ)^j := by dsimp [Z]; field_simp [hqy.ne']
  have heN : Z/((q:ℝ)*(N:ℝ))=((2:ℝ)^j*y)/(N:ℝ) := by dsimp [Z]; field_simp
  have hS := hscale j hj
  unfold minorAPCountScaleAt at hS
  dsimp [y] at heT
  have h := hAP Y a q Z Z A hq hA hs le_rfl (by simpa only [heT] using hS)
  simpa only [heN] using h

/-- The two valid applications for an actual centered AP. At the
edge this uses the short prefix scales. On the upper side only
the centered AP scales are needed. -/
theorem minorCloseAP_polylog_of_scales {κ : ℕ} (hκ : 2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y m r J : ℕ) (V A : ℝ), 0<r → 0≤A →
        (r:ℝ)*y≤2*V →
        ((m:ℝ)<3*V → (min Y ⌊4*V⌋₊:ℕ)<(2:ℝ)^J*((r:ℝ)*y) ∧
          minorAPPrefixScales N J y α A) →
        (3*V≤(m:ℝ) → minorAPCountScaleAt N y α A ((2*V)/((r:ℝ)*y))) →
        ((minorSmoothProgression Y y ((m:ℝ)-V) (2*V) (m%r) r).card:ℝ) ≤
          if (m:ℝ)<3*V then y+1 + ∑ j ∈ range J,
             (C*A)*((friables N y).card:ℝ)*(((2:ℝ)^j*y)/(N:ℝ))^α*log (N:ℝ)
          else (C*A)*((friables N y).card:ℝ)*((2*V)/((r:ℝ)*(N:ℝ)))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hpref⟩ := minorAPPrefix_polylog_of_scales hκ
  obtain ⟨D,hD,hAP⟩ := minorSmoothProgression_polylog_all_of_scale hκ
  refine ⟨C+D,by positivity,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hpref,hAP,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)]
    with N hpref hAP hy hN
  dsimp only at hpref hAP ⊢
  intro Y m r J V A hr hA hs hedge hupper
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  have hy0 : 0<y := by linarith [hy.1]
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hN0 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  by_cases hm : (m:ℝ)<3*V
  · obtain ⟨hJ,hscales⟩ := hedge hm
    rw [ite_eq_left hm]
    have hsub := Finset.card_le_card (minorCloseAP_subset_lower_prefix Y m r (y:=y) hm)
    have hp := hpref (min Y ⌊4*V⌋₊) (m%r) r J A hr hA hJ hscales
    refine ((Nat.cast_le.mpr hsub).trans hp).trans ?_
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    gcongr
    exact le_add_of_nonneg_right hD.le
  · have he := minorCloseAP_upper_eligible (not_lt.mp hm) hs
    rw [ite_eq_right hm]
    have h := hAP Y (m%r) r ((m:ℝ)-V) (2*V) A hr hA he.1 he.2
      (hupper (not_lt.mp hm))
    refine h.trans ?_
    have hV : 0≤2*V := (mul_nonneg hr0.le hy0.le).trans hs
    gcongr
    linarith [hC.le]

end
end Patience.Sharp
