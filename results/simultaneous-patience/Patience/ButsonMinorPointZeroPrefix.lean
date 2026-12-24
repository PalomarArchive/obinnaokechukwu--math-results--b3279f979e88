module
public import Patience.ButsonMinorPointSourceFiberRatio

/-! # Harper near component: the true zero-residue prefix

The near case is not included in the nonzero maximum. The same
actual prefix comparison applies directly to the actual zero class
at each fixed second factor, including δ=0. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Use the compatible local Ψ ratio on a full prefix of the
actual right cutoff (including the zero residue). -/
theorem minorAPPrefix_of_true_local_ratio {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (Y a r : ℕ) (A : ℝ), 0<r → 0≤A → y≤(Y:ℝ)/(r:ℝ) →
        minorTrueRatioAt Y y α A 16 →
        ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤
          (C*A)*((friables Y y).card:ℝ)*(1/(r:ℝ))^α*log (N:ℝ) := by
  obtain ⟨D,hD,hpref⟩ := minorAPPrefix_polylog_at_anchor_of_scales_geom hκ
  let C := D+3/(log (2:ℝ))
  have hL : 0<log (2:ℝ) := log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  filter_upwards [hpref,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ)] with N hpref hy hN
  dsimp only
  intro Y a r A hr hA hY hRatio
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let M := A*((friables Y y).card:ℝ)*(1/(r:ℝ))^α
  have hy1 : (1:ℝ)≤y := (by norm_num : (1:ℝ)≤2).trans hy.1
  have hy0 := zero_lt_one.trans_le hy1
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hYdiv : 0<(Y:ℝ)/r := hy0.trans_le hY
  have hY0 : (0:ℝ)<Y := (div_pos_iff_of_pos_right hr0).1 hYdiv
  have hY0n : 0<Y := by exact_mod_cast hY0
  have hY16 : (Y:ℝ)/(r:ℝ)≤16*(Y:ℝ) := (div_le_self hY0.le hr1).trans (by linarith)
  have he : (Y:ℝ)/((r:ℝ)*(Y:ℝ))=1/(r:ℝ) := by field_simp
  have hinit := hRatio _ hYdiv hY16
  rw [div_div,he] at hinit
  have hin := minorAPPrefix_initial_absorb hy.1 hY hinit
  change y+1≤3*M at hin
  obtain ⟨J,hJ,hlast⟩ := minorAPPrefix_exists_cover (Y:=(Y:ℝ)) (mul_pos hr0 hy0)
  have hsc := minorAPPrefixScales_of_ratio_at hy1 hr (le_rfl : Y≤Y) (by norm_num) hlast hRatio
  have h := hpref Y a r J Y A hY0n hr hA hJ hlast hsc
  rw [he] at h
  have h' : ((minorSmoothProgression Y y 0 Y a r).card:ℝ) ≤ y+1 + D*M*log (N:ℝ) := by
    simpa only [M,mul_assoc] using h
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hlog := log_le_log (by norm_num : (0:ℝ)<2) hN2
  have hM : 0≤M := by dsimp [M]; positivity
  have hv : 1≤log (N:ℝ)/log 2 := (le_div_iff₀ hL).2 (by simpa using hlog)
  have hm : 3*M≤(3/log (2:ℝ))*M*log (N:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0≤3*M)
    calc
      _ ≤ (3*M)*(log (N:ℝ)/log 2) := by simpa only [mul_one] using hh
      _ = _ := by ring
  have hC' : ((minorSmoothProgression Y y 0 Y a r).card:ℝ)≤C*M*log (N:ℝ) := by
    dsimp [C]
    nlinarith only [h',hin,hm]
  exact hC'.trans_eq (by dsimp [M,y,α]; ring)

/-- The actual zero-residue prefix envelope, without requiring an
off-zero maximum or replacing the true right-cutoff Ψ factor. -/
theorem minorAPZeroPrefixEnvelope_of_true_local_ratio {κ : ℕ} (hκ : 3≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      ∀ (S : Finset ℕ) (Y r : ℕ) (A : ℝ), 0<r → 0≤A →
        S⊆friables Y y → y≤(Y:ℝ)/(r:ℝ) → minorTrueRatioAt Y y α A 16 →
        (∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ)) ≤
          (C*A)*((friables Y y).card:ℝ)^2*(1/(r:ℝ))^α*log (N:ℝ) := by
  obtain ⟨C,hC,hpref⟩ := minorAPPrefix_of_true_local_ratio hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [hpref,eventually_ge_atTop (2:ℕ)] with N hpref hN
  dsimp only
  intro S Y r A hr hA hS hY hR
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let D := (C*A)*((friables Y y).card:ℝ)*(1/(r:ℝ))^α*log (N:ℝ)
  have hN2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by linarith
  have hlog := log_nonneg hN1
  have hD : 0≤D := by dsimp [D]; positivity
  have hS' : (S.card:ℝ)≤((friables Y y).card:ℝ) := by exact_mod_cast Finset.card_le_card hS
  calc
    _ ≤ ∑ _m ∈ S, D := Finset.sum_le_sum (fun m _ => hpref Y (m%r) r A hr hA hY hR)
    _ ≤ ((friables Y y).card:ℝ)*D := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS' hD
    _ = _ := by dsimp [D,y,α]; ring

end
end Patience.Sharp
