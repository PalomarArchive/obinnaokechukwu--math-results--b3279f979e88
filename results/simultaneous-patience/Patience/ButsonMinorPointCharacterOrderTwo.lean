module
public import Patience.ButsonMinorPointCharacterEuler
public import Patience.ButsonMajorPerronGoodPrime

/-! # Source order-two comparison and the omitted modulus primes

Soundararajan, arXiv:0707.0299, Lemma 5.2, comparison (5.2).
The phase is doubled before the actual prime cosine mass comparison.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Actual twisted prime discrepancy in Harper's Euler bound. -/
def smoothCharacterDiscrepancy {m : ℕ} (χ : DirichletCharacter ℂ m) (y a t : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, if p∣m then 0 else
    (p:ℝ)^(-a)*(1-(χ (p:ZMod m)*Complex.exp (-(t:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))).re)

private theorem orderTwo_square_loss (z : ℂ) (hz : ‖z‖≤1) :
    1-(z^2).re≤4*(1-z.re) := by
  have hsq : ‖z‖^2≤1 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr hz |>.trans_eq (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  rw [pow_two,Complex.mul_re]
  nlinarith [sq_nonneg (1-z.re)]

private theorem orderTwo_complex_phase_re (l t : ℝ) :
    (Complex.exp (-(t:ℂ)*Complex.I*(l:ℂ))).re = cos (t*l) := by
  rw [Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.neg_re,Complex.neg_im,mul_zero,zero_mul,sub_zero,neg_zero,
    add_zero,zero_add,mul_one,exp_zero,one_mul,neg_mul,cos_neg]

private theorem orderTwo_complex_phase_norm (l t : ℝ) :
    ‖Complex.exp (-(t:ℂ)*Complex.I*(l:ℂ))‖=1 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.neg_re,Complex.neg_im,mul_zero,zero_mul,sub_zero,neg_zero,exp_zero]

private theorem orderTwo_prime_phase_sq (l t : ℝ) :
    (Complex.exp (-(t:ℂ)*Complex.I*(l:ℂ)))^2 =
      Complex.exp (-(↑(2*t):ℂ)*Complex.I*(l:ℂ)) := by
  rw [pow_two,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact order-two specialization of (5.2), keeping the coprimality mask. -/
theorem smoothCharacterDiscrepancy_order_two {m : ℕ} (χ : DirichletCharacter ℂ m)
    (hχ : χ^2=1) (y a t : ℝ) :
    (∑ p ∈ saddlePrimes y, if p∣m then 0 else
      (1-cos ((2*t)*log (p:ℝ)))*(p:ℝ)^(-a)) ≤ 4*smoothCharacterDiscrepancy χ y a t := by
  unfold smoothCharacterDiscrepancy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro p hp
  by_cases hd : p∣m
  · simp [hd]
  simp only [ite_eq_right hd]
  have hu : IsUnit (p:ZMod m) := by
    rwa [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd (mem_saddlePrimes.mp hp).1]
  let E := Complex.exp (-(t:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))
  let z := χ (p:ZMod m)*E
  have hz : ‖z‖≤1 := by
    rw [show z=χ (p:ZMod m)*E from rfl,norm_mul,orderTwo_complex_phase_norm,mul_one]
    exact χ.norm_le_one _
  have hχp : (χ (p:ZMod m))^2=1 := by
    rw [← MulChar.pow_apply' χ two_ne_zero,hχ,MulChar.one_apply hu]
  have hzsq : z^2 = Complex.exp (-(↑(2*t):ℂ)*Complex.I*(Real.log (p:ℝ):ℂ)) := by
    rw [show z=χ (p:ZMod m)*E from rfl,mul_pow,hχp,one_mul,orderTwo_prime_phase_sq]
  have h := orderTwo_square_loss z hz
  rw [hzsq,orderTwo_complex_phase_re] at h
  calc
    _ ≤ (4*(1-z.re))*(p:ℝ)^(-a) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by unfold z E; ring

/-- Logarithmic bound on the contribution discarded at primes dividing m.
The only assumptions are positivity of the modulus and of the real part. -/
theorem smoothCharacter_removed_prime_mass_le {m : ℕ} (hm : 0<m)
    (y t : ℝ) {a : ℝ} (ha : 0<a) :
    (∑ p ∈ saddlePrimes y, if p∣m then
      (1-cos (t*log (p:ℝ)))*(p:ℝ)^(-a) else 0) ≤ 2*log (m:ℝ)/log 2 := by
  let P := (saddlePrimes y).filter (fun p => p∣m)
  let W (p : ℕ) := (1-cos (t*log (p:ℝ)))*(p:ℝ)^(-a)
  have hsub : P⊆m.primeFactors := by
    intro p hp
    have hv := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_saddlePrimes.mp hv.1).1,hv.2,hm.ne'⟩
  have hc : (2:ℕ)^P.card ≤ m := by
    calc
      _ = ∏ _ ∈ P, (2:ℕ) := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod (fun p hp =>
        (mem_saddlePrimes.mp (Finset.mem_filter.mp hp).1).1.two_le)
      _ ≤ m := Nat.le_of_dvd hm
        ((Finset.prod_dvd_prod_of_subset P m.primeFactors _ hsub).trans (Nat.prod_primeFactors_dvd m))
  have hlog := log_le_log (show (0:ℝ)<(2:ℝ)^P.card by positivity)
    (show (2:ℝ)^P.card ≤ (m:ℝ) by exact_mod_cast hc)
  rw [log_pow] at hlog
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  calc
    _ = ∑ p ∈ P, W p := (Finset.sum_filter _ _).symm
    _ ≤ ∑ _ ∈ P, (2:ℝ) := Finset.sum_le_sum (fun p hp => by
      have hp' := (mem_saddlePrimes.mp (Finset.mem_filter.mp hp).1).1
      have hp1 : (1:ℝ)≤p := by exact_mod_cast hp'.one_lt.le
      unfold W
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (cos_le_one _))
        (rpow_le_one_of_one_le_of_nonpos hp1 (by linarith))).trans (by linarith [neg_one_le_cos (t*log (p:ℝ))]))
    _ = (P.card:ℝ)*2 := by simp
    _ ≤ _ := (le_div_iff₀ h2).mpr (by nlinarith)

/-- Restricted long-frequency part of the order-two bound, with actual
moduli m≤y^B for fixed B, and arbitrary requested fixed y-power saving.
This deliberately does not include the central segment near t=0. -/
theorem smoothCharacterEuler_order_two_restricted_long {b B M : ℝ}
    (hb : b<1) (hB : 0≤B) (hM : 0≤M) :
    ∀ᶠ y : ℝ in atTop, ∀ (a t : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m),
      0<a → a≤b → 0<m → (m:ℝ)≤y^B → χ^2=1 →
      (log y)⁻¹≤|2*t| → |2*t|≤√y →
      ‖smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
        ‖smoothCharacterEuler y (1 : DirichletCharacter ℂ m) (a:ℂ)‖ * y^(-M) := by
  obtain ⟨c,hc,hmass⟩ := smoothPerronPrimeCosineMass_restricted
  let K := 1+4*M+2*B/log 2
  have h₂ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hK : 0<K := by dsimp [K]; positivity
  have h8 := (isLittleO_log_rpow_rpow_atTop (8:ℝ) (show 0<1-b by linarith)).bound
    (c:=c/K) (by positivity)
  filter_upwards [hmass,h8,tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (2:ℝ)]
    with y hmass hg hL hy a t m χ ha hab hm hmY hχ hT₀ hT₁
  have hy₀ : 0<y := by linarith
  have hL₀ : 0<log y := zero_lt_one.trans_le hL
  have hlogm : log (m:ℝ)≤B*log y := by
    have h := log_le_log (show (0:ℝ)<m by exact_mod_cast hm) hmY
    rwa [log_rpow hy₀] at h
  apply (smoothCharacterEuler_norm_le_principal_mul_exp χ y ha t).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change exp (-smoothCharacterDiscrepancy χ y a t) ≤ _
  rw [rpow_def_of_pos hy₀,exp_le_exp]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hL₀.le _),
    abs_of_nonneg (rpow_nonneg hy₀.le _)] at hg
  have hg' : (log y)^8≤c/K*y^(1-b) := by
    rw [← rpow_natCast]
    exact hg
  have hKpow : K*(log y)^8 ≤ c*y^(1-b) := by
    have h := mul_le_mul_of_nonneg_left hg' hK.le
    simpa only [← mul_assoc,mul_div_cancel₀ _ hK.ne'] using h
  have hAmp : K*log y ≤ c*y^(1-a)/(log y)^7 := by
    apply (le_div_iff₀ (pow_pos hL₀ 7)).mpr
    calc
      _ = K*(log y)^8 := by rw [pow_succ']; ring
      _ ≤ c*y^(1-b) := hKpow
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hc.le
  let W (p : ℕ) := (1-cos ((2*t)*log (p:ℝ)))*(p:ℝ)^(-a)
  have hs :
      (∑ p ∈ saddlePrimes y, if p∣m then 0 else W p) +
      (∑ p ∈ saddlePrimes y, if p∣m then W p else 0) =
        smoothPerronPrimeCosineMass y a (2*t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    change (if p∣m then 0 else W p) + (if p∣m then W p else 0) = W p
    split_ifs <;> simp
  have hD := smoothCharacterDiscrepancy_order_two χ hχ y a t
  have hRemoved := smoothCharacter_removed_prime_mass_le hm y (2*t) ha
  have hRm : 2*log (m:ℝ)/log 2≤(2*B/log 2)*log y := by
    calc
      _ ≤ 2*(B*log y)/log 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogm (by norm_num)) h₂.le
      _ = _ := by ring
  have hAll := hmass a (2*t) ha hT₀ hT₁
  change (∑ p ∈ saddlePrimes y, if p∣m then 0 else W p) ≤ _ at hD
  change (∑ p ∈ saddlePrimes y, if p∣m then W p else 0) ≤ _ at hRemoved
  have hK_eq : K*log y=log y+4*M*log y+(2*B/log 2)*log y := by dsimp [K]; ring
  nlinarith only [hAmp,hAll,hs,hD,hRemoved,hRm,hK_eq,hL₀]

end
end Patience.Sharp
