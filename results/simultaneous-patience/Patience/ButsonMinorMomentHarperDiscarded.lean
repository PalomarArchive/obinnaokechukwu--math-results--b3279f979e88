module
public import Patience.ButsonMinorMomentHarperLocalRatio
public import Patience.ButsonMinorPointSourceScale

/-! The genuine low-friable count discarded in the source
Halász–Montgomery argument. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- For all sufficiently small actual relative amplitudes v,
the true discarded friable count below v³X is ≤Ψ v²/4. -/
theorem harperDiscarded_fraction_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ v₀ : ℝ, 0<v₀ ∧ v₀≤1 ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      ∀ v : ℝ, 0<v → v≤v₀ →
        (((friables X y).filter (fun n : ℕ => (n:ℝ)<v^3*(X:ℝ))).card:ℝ) ≤
          ((friables X y).card:ℝ)*(v^2/4) := by
  obtain ⟨A,hA,hRatio⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  let v₀ := min (1:ℝ) ((1/(4*A))^2)
  refine ⟨v₀,by dsimp [v₀]; positivity,min_le_left _ _,?_⟩
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hκp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  filter_upwards [hRatio,smoothSaddle_eventually_lower_test hκp (by norm_num) hLow,
    eventually_ge_atTop (1:ℕ)] with X hRatio hα hX
  dsimp only
  intro v hv0 hv
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let B := v^3*(X:ℝ)
  let Ψ : ℝ := (friables X y).card
  have hXR : (0:ℝ)<X := by exact_mod_cast hX
  have hv1 : v≤1 := hv.trans (min_le_left _ _)
  have hB : B≤X := by
    have hh := pow_le_pow_left₀ hv0.le hv1 3
    exact (mul_le_mul_of_nonneg_right hh hXR.le).trans_eq (by norm_num)
  have hS : ((friables X y).filter (fun n : ℕ => (n:ℝ)<B)) ⊆ friables ⌊B⌋₊ y := by
    intro n hn
    obtain ⟨hf,hb⟩ := mem_filter.mp hn
    obtain ⟨_,hn0,hnP⟩ := mem_friables_iff.mp hf
    exact mem_friables_iff.mpr ⟨Nat.le_floor hb.le,hn0,hnP⟩
  have hm := hRatio B (by dsimp [B]; positivity) (by simpa using hB)
  have he : B/(X:ℝ)=v^3 := by dsimp [B]; field_simp
  rw [he] at hm
  have hTail : (v^3)^α≤v^2*√v := by
    rw [←rpow_natCast,←rpow_mul hv0.le]
    refine (rpow_le_rpow_of_exponent_ge hv0 hv1
      (show (5:ℝ)/2≤((3:ℕ):ℝ)*α by dsimp [α,y]; norm_num; linarith)).trans_eq ?_
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_add hv0]
    norm_num
  have hvS : √v ≤1/(4*A) := by
    refine (sqrt_le_sqrt (hv.trans (min_le_right _ _))).trans_eq ?_
    exact sqrt_sq (by positivity)
  have hP : 0≤Ψ := by dsimp [Ψ]; positivity
  have hh : A*√v≤1/4 := by
    have h := mul_le_mul_of_nonneg_left hvS hA.le
    exact h.trans_eq (by field_simp)
  refine (by exact_mod_cast (card_le_card hS) :
    (((friables X y).filter (fun n : ℕ => (n:ℝ)<B)).card:ℝ)≤(friables ⌊B⌋₊ y).card).trans ?_
  calc
    _ ≤ A*Ψ*(v^3)^α := hm
    _ ≤ A*Ψ*(v^2*√v) := mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = (Ψ*v^2)*(A*√v) := by ring
    _ ≤ (Ψ*v^2)*(1/4) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
