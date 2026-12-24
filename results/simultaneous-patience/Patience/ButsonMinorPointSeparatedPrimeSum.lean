module
public import Patience.ButsonMinorPointPreciseShellScalar

/-! # Harper §3 separated prime accounting
Keep the offzero cost times prime count separate from the zero
cost times the logarithmic mixed prime sum. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Source prime shell sum with the exact zero completion mask
and separate source arithmetic coefficients. -/
theorem minorHarper_separated_prime_sum_le {X H U y α B Y : ℝ} {q j : ℕ}
    (hq : 0<q) (hX : 2≤X) (hH : 1≤H) (hH' : 2*H≤X) (hqH : (q:ℝ)≤2*H)
    (hy : 2≤y) (hyX : y≤X) (hU : 0≤U) (hα : 0≤α) (hα1 : α≤1)
    (hB : 0≤B) (_hY : 0≤Y) (hℓ : 1≤log X)
    (F : (p : ℕ) → p∈saddlePrimes y → ℝ)
    (hF : ∀ (p : ℕ) (hp : p∈saddlePrimes y), (2:ℝ)^j<(p:ℝ) →
      let r := minorPhaseDen q p
      F p hp ≤ B*Y^2*log X*
        ((r:ℝ)^(1-α)*(1+log (r:ℝ)) + U*(1/(2*H))^α*
          (if p∣q then (1:ℝ) else 1/(p:ℝ)))) :
    (∑ p ∈ (saddlePrimes y).attach, if (2:ℝ)^j<(p.1:ℝ) then F p.1 p.2 else 0) ≤
      (4*B)*y*Y^2*H^(1-α)*(log X)^2 +
        (18*B/log 2)*U*Y^2*H^(-α)*(log X)^2 := by
  classical
  let S := saddlePrimes y
  let W (p : ℕ) : ℝ := if p∣q then 1 else 1/(p:ℝ)
  let A₁ := (4*B)*Y^2*H^(1-α)*(log X)^2
  let A₂ := B*U*Y^2*H^(-α)*log X
  have hH0 := zero_lt_one.trans_le hH
  have hX0 : 0<X := by linarith
  have hy0 : 0<y := by linarith
  have hlog := log_nonneg (by linarith : 1≤X)
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hA₁ : 0≤A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0≤A₂ := by dsimp [A₂]; positivity
  have hps (p : ℕ) (hp : p∈S) (hc : (2:ℝ)^j<(p:ℝ)) :
      F p hp≤A₁+A₂*(W p) := by
    let r := minorPhaseDen q p
    have hp' := (mem_saddlePrimes.mp hp).1
    have hr := (minorPhase_reduce hq hp' (Nat.coprime_one_left q) 0).1
    have hrq := (minorPhase_reduce hq hp' (Nat.coprime_one_left q) 0).2.1
    have hr0 : (0:ℝ)<r := by exact_mod_cast hr
    have hrq' : (r:ℝ)≤q := by exact_mod_cast hrq
    have hlg := log_le_log hr0 (hrq'.trans (hqH.trans hH'))
    have hlogr : 0≤1+log (r:ℝ) :=
      (zero_le_one.trans (by linarith [log_nonneg (show (1:ℝ)≤r by exact_mod_cast hr)]))
    have hpow : (r:ℝ)^(1-α)≤2*H^(1-α) := by
      refine (rpow_le_rpow hr0.le (hrq'.trans hqH) (sub_nonneg.mpr hα1)).trans ?_
      rw [mul_rpow (by norm_num) hH0.le]
      exact mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (rpow_one _)) (by positivity)
    have hwn : 0≤W p := by dsimp [W]; split_ifs <;> positivity
    have hpw : (1/(2*H))^α≤H^(-α) := by
      rw [rpow_neg hH0.le,← inv_rpow hH0.le,← one_div]
      exact rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hH0 (by linarith)) hα
    have h := hF p hp hc
    change F p hp≤B*Y^2*log X*((r:ℝ)^(1-α)*(1+log (r:ℝ)) + U*(1/(2*H))^α*(W p)) at h
    calc
      _ ≤ _ := h
      _ ≤ (B*Y^2*log X)*((2*H^(1-α))*(2*log X)+U*H^(-α)*(W p)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul hpow (by linarith) hlogr (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw hU) hwn
      _ = _ := by dsimp [A₁,A₂]; ring
  have hFsum :
      (∑ p ∈ S.attach, if (2:ℝ)^j<(p.1:ℝ) then F p.1 p.2 else 0) ≤
        ∑ p ∈ S.attach, (A₁+A₂*(if (2:ℝ)^j<(p.1:ℝ) then W p.1 else 0)) := by
    apply Finset.sum_le_sum
    intro p _
    split_ifs with h
    · exact hps p.1 p.2 h
    · simpa using hA₁
  have hcard : (S.card:ℝ)≤y := by
    refine (Nat.cast_le.mpr (show S.card≤⌊y⌋₊ by
      calc
        _ ≤ (Icc 1 ⌊y⌋₊).card := Finset.card_le_card (by
          intro p hp
          obtain ⟨hp',hpy⟩ := mem_saddlePrimes.mp hp
          exact Finset.mem_Icc.mpr ⟨hp'.pos,Nat.le_floor hpy⟩)
        _ = _ := by simp [Nat.card_Icc])).trans (Nat.floor_le hy0.le)
  have hweight :
      (∑ p ∈ S.attach, if (2:ℝ)^j<(p.1:ℝ) then W p.1 else 0) ≤ (18/log 2)*log X := by
    have he := Finset.sum_attach S (fun p : ℕ => if (2:ℝ)^j<(p:ℝ) then W p else 0)
    rw [he,← Finset.sum_filter]
    have hh : (∑ p ∈ S.filter (fun p : ℕ => (2:ℝ)^j<(p:ℝ)), W p) ≤
        ∑ p ∈ S.filter (fun p : ℕ => (2:ℝ)^j≤(p:ℝ)), W p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.le⟩
      · intro p _ _
        dsimp [W]; split_ifs <;> positivity
    have hlogq := log_le_log (show (0:ℝ)<q by exact_mod_cast hq) (hqH.trans hH')
    have hlogy := log_le_log hy0 hyX
    refine hh.trans ((minorHarper_prime_shell_weight_le hy q j hq).trans ?_)
    have hd : log (2:ℝ)≤((j:ℝ)+1)*log 2 := by
      have hj : (1:ℝ)≤(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      exact le_mul_of_one_le_left hlog2.le hj
    calc
      _ ≤ (18*log X)/(((j:ℝ)+1)*log 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ ≤ (18*log X)/log 2 := div_le_div_of_nonneg_left (by positivity) hlog2 hd
      _ = _ := by ring
  have he : (∑ p ∈ S.attach, (A₁+A₂*(if (2:ℝ)^j<(p.1:ℝ) then W p.1 else 0))) =
      (S.card:ℝ)*A₁ + A₂*(∑ p ∈ S.attach, if (2:ℝ)^j<(p.1:ℝ) then W p.1 else 0) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
    simp
  rw [he] at hFsum
  have h₁ := mul_le_mul_of_nonneg_right hcard hA₁
  have h₂ := mul_le_mul_of_nonneg_left hweight hA₂
  exact hFsum.trans ((add_le_add h₁ h₂).trans_eq (by dsimp [A₁,A₂]; ring))

end
end Patience.Sharp
