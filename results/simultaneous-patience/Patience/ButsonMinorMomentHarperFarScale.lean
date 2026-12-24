module
public import Patience.ButsonMinorMomentHarperFarRow
public import Patience.ButsonMinorMomentHarperLocalRatio

/-! Scalar dyadic count transfer in Harper Proposition 3.
All count values in the eventual wrapper are genuine Ψ. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- Convert the exact upper-end dyadic smooth count into a
weighted term at the source global count. -/
theorem harperFar_dyadic_weight_of_ratio {X M y K α A P Q : ℝ}
    (hX : 0<X) (hM : 0<M) (hy : 0<y) (hK : 0<K)
    (hMlow : X/(2*y*K)≤M)
    (hα : 0≤α) (hα1 : α≤1) (hA : 0≤A) (hP : 0≤P)
    (hcount : Q≤A*P*(2*M/X)^α) :
    (X/M)*Q ≤ 4*A*P*y^(1-α)*K^(1-α) := by
  let Z := X/M
  have hZ : 0<Z := div_pos hX hM
  have hZup : Z≤2*y*K := by
    apply (div_le_iff₀ hM).2
    have hh := (div_le_iff₀ (show 0<2*y*K by positivity)).1 hMlow
    simpa only [mul_comm] using hh
  have hpow2 : (2:ℝ)^α≤2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one _)
  have hpow2' : (2:ℝ)^(1-α)≤2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (rpow_one _)
  have hchange : Z*(2*M/X)^α=(2:ℝ)^α*Z^(1-α) := by
    have hz : 2*M/X=2/Z := by dsimp [Z]; field_simp
    rw [hz,div_rpow (by norm_num) hZ.le,rpow_sub hZ,rpow_one]
    ring
  calc
    _ ≤ Z*(A*P*(2*M/X)^α) := mul_le_mul_of_nonneg_left hcount hZ.le
    _ = (A*P)*(Z*(2*M/X)^α) := by ring
    _ = (A*P)*((2:ℝ)^α*Z^(1-α)) := by rw [hchange]
    _ ≤ (A*P)*(2*(2*y*K)^(1-α)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpow2 (rpow_le_rpow hZ.le hZup (sub_nonneg.mpr hα1))
          (by positivity) (by norm_num)) (by positivity)
    _ = (A*P)*(2*((2:ℝ)^(1-α)*y^(1-α)*K^(1-α))) := by
      rw [mul_rpow (by positivity) hK.le,mul_rpow (by norm_num) hy.le]
    _ ≤ (A*P)*(2*(2*y^(1-α)*K^(1-α))) := by gcongr
    _ = _ := by ring

/-- The exact global-to-local ratio for the actual y supplies the
source weighted dyadic loss, with no latent density assumption. -/
theorem harperFar_dyadic_weight_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (M : ℕ) (K : ℝ), 0<M → 2*M≤X → 0<K →
        (X:ℝ)/(2*y*K)≤M →
        ((X:ℝ)/(M:ℝ))*((friables (2*M) y).card:ℝ) ≤
          C*((friables X y).card:ℝ)*y^(1-α)*K^(1-α) := by
  obtain ⟨A,hA,hscale⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  refine ⟨4*A,by positivity,?_⟩
  have hp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hp
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have hh : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by dsimp [b]; linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<2*(κ:ℝ))]
  have hb : 1-1/(κ:ℝ)<b := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : 0<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  filter_upwards [hscale,saddleCutoff_admissible hp,
    smoothSaddle_eventually_lower_test hp (by norm_num) hLow,
    smoothSaddle_eventually_upper_test hp hb0 hb1 hb,eventually_ge_atTop (1:ℕ)]
    with X hcount hy hα hα1 hX
  dsimp only
  intro M K hM hMX hK hMlow
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  have hXR : (0:ℝ)<X := by exact_mod_cast hX
  have hMR : (0:ℝ)<M := by exact_mod_cast hM
  have hyR : 0<y := by dsimp [y]; linarith [hy.1]
  have hApply := hcount ((2*M:ℕ):ℝ)
    (by exact_mod_cast (show 0<2*M by omega)) (by simpa using (show ((2*M:ℕ):ℝ)≤X by exact_mod_cast hMX))
  rw [Nat.floor_natCast] at hApply
  change (friables (2*M) y).card≤A*((friables X y).card:ℝ)*
    (((2*M:ℕ):ℝ)/(X:ℝ))^α at hApply
  push_cast at hApply
  exact harperFar_dyadic_weight_of_ratio hXR hMR hyR hK hMlow
    (by linarith) (by linarith) hA.le (by positivity) hApply

end
end Patience.Sharp
