module
public import Patience.ButsonMinorMomentFouvryPrimeSum
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The source logarithmic cost, from the exact finite harmonic sums,
number of active dyadic blocks, and number of prime divisors. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem fouvry_harmonic_le (X : ℕ) :
    (∑ j∈Icc 1 X, (1:ℝ)/j)≤1+Real.log X := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log X

private theorem log2_two_mul_le_log {X : ℕ} (hX : 0<X) :
    ((X.log2:ℕ):ℝ) ≤ 2*Real.log X := by
  have h := (Nat.le_log2 hX.ne').mp (le_rfl : X.log2≤X.log2)
  have hc : (2:ℝ)^X.log2≤X := by exact_mod_cast h
  have hlog := Real.log_le_log (pow_pos (by norm_num) _) hc
  rw [Real.log_pow] at hlog
  have htwo : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg X.log2)
  linarith

private theorem primeFactors_card_le_log {q : ℕ} (hq : 0<q) :
    (q.primeFactors.card:ℝ)≤2*Real.log q := by
  have hprod : 2^q.primeFactors.card≤∏ p∈q.primeFactors, p := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (s:=q.primeFactors) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le :
        ∀ p∈q.primeFactors, (2:ℕ)≤p))
  have hle := hprod.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  have h0 := (Nat.le_log2 hq.ne').mpr hle
  exact (by exact_mod_cast h0 : (q.primeFactors.card:ℝ)≤q.log2).trans (log2_two_mul_le_log hq)

/-- Exact sum of the source's two rational prime weights is bounded
by a harmonic sum and the number of distinct prime divisors. -/
theorem fouvryPrimeWeights_log_le {X q : ℕ} (hq : 0<q) (y : ℝ) :
    (∑ p∈fouvryPrimeIndices X y, if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)) ≤
      1+Real.log X+2*Real.log q := by
  classical
  let P := fouvryPrimeIndices X y
  have hsub : P ⊆ Icc 1 X := fun p hp => (mem_filter.mp hp).1
  have hqsub : P.filter (fun p => p∣q) ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hpP,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpP).2.1,hd,hq.ne'⟩
  have hf p (hp : p∈P) :
      (if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)) ≤ 1/p + (if p∣q then 1 else 0) := by
    have hp1 : (1:ℝ)≤p := by exact_mod_cast (mem_Icc.mp (hsub hp)).1
    by_cases h : p∣q
    · simp only [ite_eq_left h]
      have hs : 1≤Real.sqrt (p:ℝ) := by simpa using Real.sqrt_le_sqrt hp1
      have hv : 1/Real.sqrt (p:ℝ)≤1 :=
        (div_le_iff₀ (by positivity : 0<Real.sqrt (p:ℝ))).mpr (by simpa using hs)
      exact hv.trans (le_add_of_nonneg_left (by positivity))
    · simp [h]
  calc
    _ ≤ ∑ p∈P, ((1:ℝ)/p + (if p∣q then 1 else 0)) := sum_le_sum hf
    _ = (∑ p∈P, (1:ℝ)/p)+((P.filter (fun p => p∣q)).card:ℝ) := by
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ (∑ p∈Icc 1 X, (1:ℝ)/p)+(q.primeFactors.card:ℝ) := add_le_add
      (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity))
      (by exact_mod_cast card_le_card hqsub)
    _ ≤ _ := add_le_add (fouvry_harmonic_le X) (primeFactors_card_le_log hq)

/-- The fully composed logarithmic cost of the actual harmonic
factor, actual dyadic count, and the two kinds of prime weights. -/
theorem fouvryFiniteFactor_log_le {X q : ℕ} (hX : 0<X) (hq : 0<q)
    {T y : ℝ} (hT : 1≤T) (hTX : T*T=X) :
    fouvrySumFactor X T *
        (∑ p∈fouvryPrimeIndices X y, if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)) ≤
      12*(1+Real.log ((q:ℝ)*X))^3 := by
  let L := 1+Real.log ((q:ℝ)*X)
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hlogX := Real.log_nonneg hx1
  have hlogQ := Real.log_nonneg hq1
  have hL' : L=1+Real.log q+Real.log X := by
    dsimp [L]
    rw [Real.log_mul (by positivity) (by positivity)]
    ring
  have hL : 1≤L := by linarith
  have hF : 0<⌊T⌋₊ := Nat.le_floor (n:=1) (by exact_mod_cast hT)
  have hFX : ⌊T⌋₊ ≤ X := by
    have htx : T≤X := by rw [←hTX]; nlinarith
    exact_mod_cast (Nat.floor_le (by linarith : 0≤T)).trans htx
  have hlogF : Real.log (⌊T⌋₊:ℕ)≤Real.log X :=
    Real.log_le_log (by exact_mod_cast hF) (by exact_mod_cast hFX)
  have hcount : (((⌊T⌋₊:ℕ).log2+1:ℕ):ℝ)≤2*L := by
    push_cast
    linarith [log2_two_mul_le_log hF]
  have hhar : 1+2*∑ j∈Icc 1 X, (1:ℝ)/j ≤ 3*L := by
    linarith [fouvry_harmonic_le X]
  have hP := fouvryPrimeWeights_log_le (X:=X) hq y
  have hP' : (∑ p∈fouvryPrimeIndices X y, if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ))≤2*L := by
    linarith
  unfold fouvrySumFactor
  calc
    _ ≤ (3*L)*(2*L)*(2*L) := by
      apply mul_le_mul
      · apply mul_le_mul hhar hcount
        · positivity
        · positivity
      · exact hP'
      · exact sum_nonneg (fun p _ => by split <;> positivity)
      · positivity
    _ = _ := by dsimp [L]; ring

end
end Patience.Sharp
