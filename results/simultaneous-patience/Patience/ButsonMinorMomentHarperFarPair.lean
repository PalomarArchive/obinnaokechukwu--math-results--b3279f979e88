module
public import Patience.ButsonMinorMomentHarperFarWeighted
public import Patience.ButsonMinorMomentRows

/-! The full geometric pair estimate outside Harper's
localization window, including the off-zero count term. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The actual source geometric term is nonnegative. -/
theorem momentIntervalKernel_nonneg (A B : ℕ) (θ : ℝ) :
    0≤momentIntervalKernel A B θ := by
  unfold momentIntervalKernel
  split <;> positivity

/-- The actual kernel is bounded by its interval length. -/
theorem momentIntervalKernel_le_length (A B : ℕ) (θ : ℝ) :
    momentIntervalKernel A B θ≤((B-A:ℕ):ℝ) := by
  unfold momentIntervalKernel
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- All source geometric pair weights outside the original
localization window fit within a single Ψ log²X K^(−7/20) bound. -/
theorem harperFar_pair_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (T q a : ℕ) (K η : ℝ) (S : Finset ℕ),
        2≤K → K≤(X:ℝ)^((1:ℝ)/10) →
        (X:ℝ)^((97:ℝ)/100)≤T → (X:ℝ)/(2*y*K)≤T →
        (∀ m∈S, m∈friables X y ∧ T<m ∧ (m:ℝ)≤(X:ℝ)/K) →
        0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
        |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        (K*(log (X:ℝ))^12≤q ∨ K^2*y*(log (X:ℝ))^12/(X:ℝ)≤|η|) →
        (∑ m∈S, momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/(q:ℝ)+η))) ≤
          C*((friables X y).card:ℝ)*(log (X:ℝ))^2*K^(-(7:ℝ)/20) := by
  classical
  obtain ⟨C,hC,hWeighted⟩ := harperFar_weighted_eventual hκ
  obtain ⟨A,hA,hRatio⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  refine ⟨C+A,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ0 : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκ0
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have hLow : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  filter_upwards [hWeighted,hRatio,ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    smoothSaddle_eventually_lower_test hκ0 (by norm_num) hLow] with X hWeighted hRatio hlog hX hAlpha
  dsimp only
  intro T q a K η S hK hKX hT hTL hS hq hqX ha hη hfar
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let R := √K
  let φ (m : ℕ) := (m:ℝ)*((a:ℝ)/q+η)
  let f (m : ℕ) := if ‖((φ m:ℝ):UnitAddCircle)‖≤1/R then (X:ℝ)/m else 0
  let Ψ : ℝ := (friables X y).card
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hK0 : 0<K := by linarith
  have hK1 : 1≤K := by linarith
  have hR : 0<R := sqrt_pos.mpr hK0
  have hle (m : ℕ) (hm : m∈S) : momentIntervalKernel 1 (X/m+1) (φ m)≤f m+R := by
    by_cases h : ‖((φ m:ℝ):UnitAddCircle)‖≤1/R
    · have hm0 : 0<m := by have hh := (hS m hm).2.1; omega
      have hmR : (0:ℝ)<m := by exact_mod_cast hm0
      have hk := momentIntervalKernel_le_length 1 (X/m+1) (φ m)
      rw [Nat.add_sub_cancel] at hk
      have hreal : ((X/m:ℕ):ℝ)≤(X:ℝ)/m := by
        apply (le_div_iff₀ hmR).2
        exact_mod_cast (Nat.div_mul_le_self X m)
      rw [show f m=(X:ℝ)/m from ite_eq_left h]
      exact (hk.trans hreal).trans (le_add_of_nonneg_right hR.le)
    · have h' := lt_of_not_ge h
      have hn : 0<‖((φ m:ℝ):UnitAddCircle)‖ :=
        (one_div_pos.mpr hR).trans h'
      have hh := one_div_le_one_div_of_le (one_div_pos.mpr hR) h'.le
      have hh' : 1/‖((φ m:ℝ):UnitAddCircle)‖≤R := by simpa only [one_div,inv_inv] using hh
      dsimp [f,momentIntervalKernel]
      rw [ite_eq_right h,zero_add,ite_eq_right hn.ne']
      exact (min_le_right _ _).trans hh'
  have hsum : (∑ m∈S,momentIntervalKernel 1 (X/m+1) (φ m))≤
      (∑ m∈S,f m)+(S.card:ℝ)*R := by
    exact (sum_le_sum hle).trans_eq (by rw [sum_add_distrib,sum_const,nsmul_eq_mul])
  have hSsub : S⊆friables ⌊(X:ℝ)/K⌋₊ y := by
    intro m hm
    obtain ⟨hf,_,hb⟩ := hS m hm
    obtain ⟨_,hm0,hs⟩ := mem_friables_iff.mp hf
    exact mem_friables_iff.mpr ⟨Nat.le_floor hb,hm0,hs⟩
  have hsc : (S.card:ℝ)≤A*Ψ*(1/K)^α := by
    have hb : (X:ℝ)/K≤X := div_le_self hX0.le hK1
    have hh := hRatio ((X:ℝ)/K) (div_pos hX0 hK0) (by simpa using hb)
    have he : ((X:ℝ)/K)/(X:ℝ)=1/K := by field_simp
    rw [he] at hh
    exact (by exact_mod_cast card_le_card hSsub :
      (S.card:ℝ)≤(friables ⌊(X:ℝ)/K⌋₊ y).card).trans hh
  have hoff : (S.card:ℝ)*R≤A*Ψ*K^(-(7:ℝ)/20) := by
    refine (mul_le_mul_of_nonneg_right hsc hR.le).trans ?_
    have hRpow : (1/K)^α*R=K^((1:ℝ)/2-α) := by
      dsimp [R]
      rw [one_div,inv_rpow hK0.le,←rpow_neg hK0.le,sqrt_eq_rpow,←rpow_add hK0]
      congr 1
      ring
    rw [mul_assoc,hRpow]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hK1 (by dsimp [α,y]; linarith)) (by positivity)
  have hOff' : (S.card:ℝ)*R≤A*Ψ*(log (X:ℝ))^2*K^(-(7:ℝ)/20) := by
    refine hoff.trans ?_
    have hL := one_le_pow₀ hlog (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (show 0≤A*Ψ by positivity))
      (show 0≤K^(-(7:ℝ)/20) by positivity)]
  have hW := hWeighted T q a K η S hK hKX hT hTL hS hq hqX ha hη hfar
  exact (hsum.trans (add_le_add hW hOff')).trans_eq (by ring)

end
end Patience.Sharp
