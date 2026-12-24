module
public import Patience.ButsonMinorMomentHarperLocalHeight
public import Patience.ButsonMinorMomentHarperLocalWave
public import Patience.ButsonMinorMomentHarperLocalizationSplit

/-! The actual Harper §4 dyadic friable row with a lower reduced
harmonic denominator. Both wave endpoints use the original y. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

private theorem harperLocalRow_eq_wave_sub (M : ℕ) (y θ : ℝ) :
    (∑ m∈momentFriableRow M y, smoothCircleChar ((m:ℝ)*θ)) =
      smoothCircleWave (2*M) y θ-smoothCircleWave M y θ := by
  classical
  have hf : (friables (2*M) y).filter (fun m : ℕ => ¬M<m) = friables M y := by
    ext m
    simp only [mem_filter,mem_friables_iff]
    constructor
    · rintro ⟨⟨_,hp,hs⟩,hm⟩
      exact ⟨le_of_not_gt hm,hp,hs⟩
    · rintro ⟨hm,hp,hs⟩
      exact ⟨⟨by omega,hp,hs⟩,not_lt_of_ge hm⟩
  unfold momentFriableRow smoothCircleWave
  rw [eq_sub_iff_add_eq,←hf,Finset.sum_filter_add_sum_filter_not]

/-- Literal dyadic row estimate for the low-denominator branch
of Harper Proposition 3, keeping the exact variable exponent. -/
theorem harperLowerDenomRow_eventually {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (M q q' a' J j : ℕ) (η : ℝ),
        (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        0<q' → q'≤q → a'.Coprime q' →
        (q':ℝ)≤(X:ℝ)^((9:ℝ)/20) →
        (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) → j≤J →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        let H := (q':ℝ)*(1+|((j:ℝ)*η)*(M:ℝ)|)
        ‖∑ m∈momentFriableRow M y,
          smoothCircleChar ((m:ℝ)*((a':ℝ)/q'+(j:ℝ)*η))‖ ≤
          C*((friables (2*M) y).card:ℝ)*(log (X:ℝ))^((7:ℝ)/2)*H^(1-3*α/2) := by
  obtain ⟨C,hC,hWave⟩ := smoothCircleWave_harperLocalHeight_logSevenHalves hκ
  refine ⟨2*C,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hκR : (8:ℝ)≤κ := by exact_mod_cast hκ
  have hαtest : (5:ℝ)/6<1-1/(κ:ℝ) := by
    have hp : (0:ℝ)<κ := by linarith
    have hh : 1/(κ:ℝ) < 1/6 := (div_lt_iff₀ hp).2 (by linarith)
    linarith
  filter_upwards [hWave,harperLocalHarmonic_height_eventually (κ:=κ),
    smoothSaddle_eventually_lower_test hκp (show (0:ℝ)<5/6 by norm_num) hαtest]
    with X hw hg hAlpha
  dsimp only
  intro M q q' a' J j η hM hMX hq' hqq' ha' hqX hJ hj hη
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let ξ := (j:ℝ)*η
  let H := (q':ℝ)*(1+|ξ*(M:ℝ)|)
  let H2 := (q':ℝ)*(1+|ξ*((2*M:ℕ):ℝ)|)
  have hq : 0<q := hq'.trans_le hqq'
  have hM2 : (X:ℝ)^((97:ℝ)/100)≤(2*M:ℕ) :=
    hM.trans (by exact_mod_cast (show M≤2*M by omega))
  obtain ⟨hG,hsize⟩ := hg M q q' J j η hM (by omega) hq hqq' hqX hJ hj hη
  obtain ⟨hG2,hsize2⟩ := hg (2*M) q q' J j η hM2 hMX hq hqq' hqX hJ hj hη
  have h1 := hw M hM (by omega) a' q' ξ hq' ha' hG hsize
  have h2 := hw (2*M) hM2 hMX a' q' ξ hq' ha' hG2 hsize2
  have h0 : 0<H := by dsimp [H]; positivity
  have hH : H≤H2 := by
    have hh : (M:ℝ)≤(2*M:ℕ) := by exact_mod_cast (show M≤2*M by omega)
    dsimp [H,H2]
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ)≤M),
      abs_of_nonneg (Nat.cast_nonneg (2*M) : (0:ℝ)≤(2*M:ℕ))]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hh (abs_nonneg ξ)) 1)
      (Nat.cast_nonneg _)
  have hα : 1-3*α/2≤0 := by dsimp [α,y]; linarith
  have hp := rpow_le_rpow_of_nonpos h0 hH hα
  have hPiece : (friables M y).card≤(friables (2*M) y).card := by
    apply card_le_card
    intro m hm
    obtain ⟨hm,hm0,hmy⟩ := mem_friables_iff.mp hm
    exact mem_friables_iff.mpr ⟨by omega,hm0,hmy⟩
  have hpc : ((friables M y).card:ℝ)≤(friables (2*M) y).card := by exact_mod_cast hPiece
  rw [harperLocalRow_eq_wave_sub]
  refine (norm_sub_le _ _).trans ?_
  have hm := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpc hC.le) (by positivity))
    (show 0≤H^(1-3*α/2) by positivity))
  have hm2 := h2.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact (add_le_add hm2 hm).trans_eq (by ring)

end
end Patience.Sharp
