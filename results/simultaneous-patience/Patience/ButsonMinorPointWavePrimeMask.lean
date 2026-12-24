module
public import Patience.ButsonMinorPointWaveAP

/-! # Harper §3 wave assembly with the exact surviving primes

The AP envelope cannot be added for primes whose completed kernel
is empty. Both near and far reductions here preserve the source
restriction p>2^j by masking with the exact zero-width identity. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The actual geometric cap vanishes when its finite interval has
length zero, including at the zero torus point. -/
theorem minorGeometricCap_zero_width (t : ℝ) : minorGeometricCap 0 t = 0 := by
  unfold minorGeometricCap
  split_ifs
  · exact Nat.cast_zero
  · rw [Nat.cast_zero, min_eq_left (by positivity)]

/-- Literal source waveform and low-factor remainder, followed by
the finite AP enclosure with true near shell cost. -/
theorem smoothCircleWave_le_harper_near_ap_prime_mask (X : ℕ) {a q : ℕ} {y δ : ℝ}
    (hq : 0<q) (ha : a.Coprime q) (hy : 1≤y)
    (hT : 1≤(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y)
    (hTB : (q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y < (X:ℝ)/((q:ℝ)*(2*(1+|δ*(X:ℝ)|)))) :
    let L := 2*(1+|δ*(X:ℝ)|)
    let B := (X:ℝ)/((q:ℝ)*L)
    let T := (q:ℝ)*L*y
    let J := ⌊log y/log 2⌋₊+1
    ‖smoothCircleWave X y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
      ((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card +
        ∑ j ∈ range J,
          √(friableCountReal (2*((2:ℝ)^j*T)) y *
            ∑ p ∈ (saddlePrimes y).attach,
              if (2:ℝ)^j<(p.1:ℝ) then
                minorHarperNearPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
              else 0) := by
  classical
  dsimp only
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let B := (X:ℝ)/((q:ℝ)*L)
  let J := ⌊log y/log 2⌋₊+1
  refine (smoothCircleWave_le_dyadic_pair X J y B T ((a:ℝ)/(q:ℝ)+δ) hT hTB
    (minorDyadic_log_cover hy)).trans ?_
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by unfold friableCountReal; positivity)
  rw [← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro p _
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let n := minorHarperCompletionLength U T p.1
  have he : (2:ℝ)^j*T=U := by dsimp [T,U]; ring
  by_cases hcut : (2:ℝ)^j<(p.1:ℝ)
  · rw [ite_eq_left hcut]
    simpa only [he, minorHarperNearPairCost,minorHarperCompletionLength,n] using
      minorHarper_shell_near_pair_le_exact_ap X j n hq (mem_saddlePrimes.mp p.2).1
        ha (zero_lt_one.trans_le hy) (mem_saddlePrimes.mp p.2).2
  · rw [ite_eq_right hcut, he]
    have hzero : minorHarperCompletionLength U T p.1 = 0 := by
      rw [← he]
      exact minorHarperCompletionLength_eq_zero (zero_le_one.trans hT)
        (mem_saddlePrimes.mp p.2).1.pos (not_lt.mp hcut)
    change (∑ n₁ ∈ minorShellRight X y U p.1, ∑ n₂ ∈ minorShellRight X y U p.1,
      minorGeometricCap (minorHarperCompletionLength U T p.1)
        (((n₁:ℝ)-(n₂:ℝ))*(p.1:ℝ)*((a:ℝ)/(q:ℝ)+δ)))≤0
    simp only [hzero,minorGeometricCap_zero_width,Finset.sum_const_zero,le_refl]

/-- The actual source waveform on the far branch, with the exact
value of the source initial distance and an automatic dyadic cover
of all right-factor distances. It does not claim a savings estimate. -/
theorem smoothCircleWave_le_harper_far_ap_prime_mask (X : ℕ) {a q : ℕ} {y δ : ℝ}
    (hq : 0<q) (ha : a.Coprime q) (hy : 1≤y) (hδ : δ≠0) (hX : 0<X)
    (hT : 1≤(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y)
    (hTB : (q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y < (X:ℝ)/((q:ℝ)*(2*(1+|δ*(X:ℝ)|)))) :
    let L := 2*(1+|δ*(X:ℝ)|)
    let B := (X:ℝ)/((q:ℝ)*L)
    let T := (q:ℝ)*L*y
    let J := ⌊log y/log 2⌋₊+1
    ‖smoothCircleWave X y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
      ((friables X y).filter (fun z : ℕ => (z:ℝ)<B)).card +
        ∑ j ∈ range J,
          √(friableCountReal (2*((2:ℝ)^j*T)) y *
            ∑ p ∈ (saddlePrimes y).attach,
              if (2:ℝ)^j<(p.1:ℝ) then
                minorHarperFarPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
              else 0) := by
  classical
  dsimp only
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let B := (X:ℝ)/((q:ℝ)*L)
  let J := ⌊log y/log 2⌋₊+1
  let Jc := ⌊log L/log 2⌋₊+1
  have hL : 1≤L := by dsimp [L]; linarith [abs_nonneg (δ*(X:ℝ))]
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  refine (smoothCircleWave_le_dyadic_pair X J y B T ((a:ℝ)/(q:ℝ)+δ) hT hTB
    (minorDyadic_log_cover hy)).trans ?_
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by unfold friableCountReal; positivity)
  rw [← Finset.sum_attach]
  apply Finset.sum_le_sum
  intro p _
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let V := (X:ℝ)/(U*L)
  let n := minorHarperCompletionLength U T p.1
  have hU : 0<U := by dsimp [U]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have he : (2:ℝ)^j*T=U := by dsimp [T,U]; ring
  have hJc : (X:ℝ)/U ≤ (2:ℝ)^Jc*V := by
    have hv : (X:ℝ)/U=L*V := by dsimp [V]; field_simp
    rw [hv]
    exact mul_le_mul_of_nonneg_right (minorDyadic_log_cover hL) hV.le
  by_cases hcut : (2:ℝ)^j<(p.1:ℝ)
  · rw [ite_eq_left hcut]
    have h := minorHarper_shell_pair_le_exact_ap X j n Jc hq (mem_saddlePrimes.mp p.2).1
      ha (zero_lt_one.trans_le hy) (mem_saddlePrimes.mp p.2).2 hδ hV hJc
    simpa only [he,minorHarperFarPairCost,minorHarperCompletionLength,n,U,L,V,Jc] using h
  · rw [ite_eq_right hcut, he]
    have hzero : minorHarperCompletionLength U T p.1 = 0 := by
      rw [← he]
      exact minorHarperCompletionLength_eq_zero (zero_le_one.trans hT)
        (mem_saddlePrimes.mp p.2).1.pos (not_lt.mp hcut)
    change (∑ n₁ ∈ minorShellRight X y U p.1, ∑ n₂ ∈ minorShellRight X y U p.1,
      minorGeometricCap (minorHarperCompletionLength U T p.1)
        (((n₁:ℝ)-(n₂:ℝ))*(p.1:ℝ)*((a:ℝ)/(q:ℝ)+δ)))≤0
    simp only [hzero,minorGeometricCap_zero_width,Finset.sum_const_zero,le_refl]

end
end Patience.Sharp
