module
public import Patience.ButsonMinorPointPrimeAccounting

/-! # Actual Harper §3 wave in terms of true AP counts

The finite source assembly keeps `L=2(1+|δX|)`, the actual factor
cutoff X/(qL), the true right cutoff and the completed quotient
interval. This is a conditional-free finite enclosure, not the
quantitative savings theorem. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- True wave shell cost from the length-only zero-residue treatment. -/
def minorHarperNearPairCost (X j : ℕ) (y δ : ℝ) (a q p : ℕ)
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) : ℝ :=
  let T := (q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
  let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
    (minorHarperCompletionLength U T p:ℝ) *
      ∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ)

/-- Literal source waveform and low-factor remainder, followed by
the finite AP enclosure with true near shell cost. -/
theorem smoothCircleWave_le_harper_near_ap (X : ℕ) {a q : ℕ} {y δ : ℝ}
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
              minorHarperNearPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha) := by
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
  simpa only [he, minorHarperNearPairCost,minorHarperCompletionLength,n] using
    minorHarper_shell_near_pair_le_exact_ap X j n hq (mem_saddlePrimes.mp p.2).1
      ha (zero_lt_one.trans_le hy) (mem_saddlePrimes.mp p.2).2

/-- The true source shell uses V=X/(2^j q L² y) and the cumulative
dyadic close-interval costs after this first distance. -/
def minorHarperFarPairCost (X j : ℕ) (y δ : ℝ) (a q p : ℕ)
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) : ℝ :=
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let V := (X:ℝ)/(U*L)
  let Jc := ⌊log L/log 2⌋₊+1
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
    ((minorHarperCompletionLength U T p:ℝ)*(minorAPCloseEnvelope S Y r y V:ℝ) +
      ∑ k ∈ range Jc, (minorAPCloseEnvelope S Y r y ((2:ℝ)^(k+1)*V):ℝ)/
        ((2:ℝ)^k*V*|(p:ℝ)*δ|))

/-- The actual source waveform on the far branch, with the exact
value of the source initial distance and an automatic dyadic cover
of all right-factor distances. It does not claim a savings estimate. -/
theorem smoothCircleWave_le_harper_far_ap (X : ℕ) {a q : ℕ} {y δ : ℝ}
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
              minorHarperFarPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha) := by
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
  have h := minorHarper_shell_pair_le_exact_ap X j n Jc hq (mem_saddlePrimes.mp p.2).1
    ha (zero_lt_one.trans_le hy) (mem_saddlePrimes.mp p.2).2 hδ hV hJc
  simpa only [he,minorHarperFarPairCost,minorHarperCompletionLength,n,U,L,V,Jc] using h


end
end Patience.Sharp
