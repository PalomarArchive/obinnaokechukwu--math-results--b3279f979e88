module
public import Patience.ButsonMinorPointShell

/-! # Harper §3: dyadic assembly before pair estimates

Every admissible left factor is in exactly one dyadic shell, with
the lower endpoint excluded and the upper endpoint included.
This gives the actual friable wave bound in terms of the completed
paired geometric sums. The arithmetic estimates for those sums,
which give the saving, do not belong to this file. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem dyadic_sum_filter {ι A : Type*} [AddCommMonoid A]
    (S : Finset ι) (v : ι → ℝ) (f : ι → A) {T : ℝ} (hT : 0≤T) (J : ℕ) :
    (∑ j ∈ Finset.range J,
      ∑ w ∈ S.filter (fun w => 2^j*T<v w ∧ v w≤2*(2^j*T)), f w) =
      ∑ w ∈ S.filter (fun w => T<v w ∧ v w≤2^J*T), f w := by
  classical
  induction J with
  | zero => simp [show ∀ w : ι, ¬(T<v w ∧ v w≤T) from fun w h => (not_lt_of_ge h.2 h.1)]
  | succ J ih =>
    rw [Finset.sum_range_succ,ih]
    let W := 2^J * T
    have hW : 0≤W := mul_nonneg (by positivity) hT
    have hTW : T≤W := by
      exact le_mul_of_one_le_left hT (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    have hW' : (2:ℝ)^(J+1)*T=2*W := by rw [pow_succ']; ring
    rw [hW']
    let S' := S.filter (fun w => T<v w ∧ v w≤2*W)
    change (∑ w ∈ S.filter (fun w => T<v w ∧ v w≤W), f w) +
      (∑ w ∈ S.filter (fun w => W<v w ∧ v w≤2*W), f w) = ∑ w ∈ S',f w
    rw [← Finset.sum_filter_add_sum_filter_not S' (fun w => v w≤W) f]
    have ha : S'.filter (fun w => v w≤W) = S.filter (fun w => T<v w ∧ v w≤W) := by
      ext w
      simp only [S',Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm,hlo,_⟩,hhi⟩
        exact ⟨hm,hlo,hhi⟩
      · rintro ⟨hm,hlo,hhi⟩
        exact ⟨⟨hm,hlo,hhi.trans (by linarith)⟩,hhi⟩
    have hb : S'.filter (fun w => ¬v w≤W) = S.filter (fun w => W<v w ∧ v w≤2*W) := by
      ext w
      simp only [S',Finset.mem_filter,not_le]
      constructor
      · rintro ⟨⟨hm,_,hhi⟩,hlo⟩
        exact ⟨hm,hlo,hhi⟩
      · rintro ⟨hm,hlo,hhi⟩
        exact ⟨⟨hm,hTW.trans_lt hlo,hhi⟩,hlo⟩
    rw [ha,hb]

/-- Exact integration of every dyadic shell up to a covering upper
power of two. No zero-width or positive-measure boundary is dropped. -/
theorem minorOrderedPairs_sum_dyadic (X J : ℕ) (y B T θ : ℝ)
    (hT : 1≤T) (hJy : y≤(2:ℝ)^J) :
    (∑ j ∈ Finset.range J, minorShellWave X y B T (2^j*T) θ) =
      ∑ w ∈ minorOrderedPairs X y B T, smoothCircleChar ((w.1:ℝ)*(w.2:ℝ)*θ) := by
  classical
  unfold minorShellWave
  rw [dyadic_sum_filter _ _ _ (zero_le_one.trans hT)]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.filter_true_of_mem
  intro w hw
  refine ⟨(Finset.mem_filter.mp hw).2.2.2.2.1,?_⟩
  exact (minorOrderedPairs_left_le hT hw).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hJy (zero_le_one.trans hT))

/-- A finite covering index under the exact source log parameter. -/
theorem minorDyadic_log_cover {y : ℝ} (hy : 1≤y) :
    y≤(2:ℝ)^(⌊log y/log 2⌋₊+1:ℕ) := by
  have hy0 : 0<y := zero_lt_one.trans_le hy
  have h₂ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hJ : log y/log 2 < (⌊log y/log 2⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : log y < (⌊log y/log 2⌋₊+1:ℕ)*log 2 := by
    exact_mod_cast (div_lt_iff₀ h₂).1 hJ
  have hp : (0:ℝ)<2^(⌊log y/log 2⌋₊+1:ℕ) := by positivity
  apply (log_le_log_iff hy0 hp).1
  rw [log_pow]
  exact hh.le

/-- The actual complete wave is bounded by the exact low-range
cardinality plus the dyadic paired geometric terms. This is the
finite stage immediately before the source estimates T_j and S_2. -/
theorem smoothCircleWave_le_dyadic_pair (X J : ℕ) (y B T θ : ℝ)
    (hT : 1≤T) (hBT : T<B) (hJy : y≤(2:ℝ)^J) :
    ‖smoothCircleWave X y θ‖ ≤ ((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card +
      ∑ j ∈ range J,
        √(friableCountReal (2*((2:ℝ)^j*T)) y *
          ∑ p ∈ saddlePrimes y,
            ∑ n₁ ∈ minorShellRight X y ((2:ℝ)^j*T) p,
              ∑ n₂ ∈ minorShellRight X y ((2:ℝ)^j*T) p,
                minorGeometricCap
                  ((⌊min (2*((2:ℝ)^j*T)/(p:ℝ)) T⌋₊+1)-(⌊((2:ℝ)^j*T)/(p:ℝ)⌋₊+1))
                  (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ)) := by
  classical
  let z := smoothCircleWave X y θ
  let d := ∑ j ∈ range J, minorShellWave X y (B:ℝ) T ((2:ℝ)^j*T) θ
  have herr := smoothCircleWave_sub_factor_sum X y B T θ hT hBT
  rw [← minorOrderedPairs_sum_dyadic X J y B T θ hT hJy] at herr
  change ‖z-d‖ ≤ _ at herr
  calc
    ‖z‖ = ‖(z-d)+d‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-d‖ + ‖d‖ := norm_add_le _ _
    _ ≤ _ := by
      refine add_le_add herr ?_
      dsimp only [d]
      refine (norm_sum_le (range J) (fun j => minorShellWave X y B T ((2:ℝ)^j*T) θ)).trans ?_
      apply Finset.sum_le_sum
      intro j hj
      have hU : 0<(2:ℝ)^j*T := mul_pos (by positivity) (zero_lt_one.trans_le hT)
      have h := minorShellWave_sq_le_pair_sum X y B T ((2:ℝ)^j*T) θ hT hU
      have hf : 0 ≤ ‖minorShellWave X y B T ((2:ℝ)^j*T) θ‖^2 := sq_nonneg _
      exact (Real.le_sqrt (norm_nonneg _) (hf.trans h)).2 h

end
end Patience.Sharp
