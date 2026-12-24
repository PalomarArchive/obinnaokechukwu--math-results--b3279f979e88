module
public import Patience.ButsonMinorPointRankin
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exact real logarithmic derivatives in the published saddle method

Hildebrand–Tenenbaum §2 and de la Bretèche–Tenenbaum §3/§5.2.
These are exact identities for the actual finite Euler product and
its first two logarithmic derivatives. The saddle-point counting
approximation and variance asymptotics are distinct analytic inputs. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set
open scoped Topology
noncomputable section

private theorem primeCast_gt_one {p : ℕ} (hp : p.Prime) : (1:ℝ)<p := by
  exact_mod_cast hp.one_lt

private theorem primeCast_pos {p : ℕ} (hp : p.Prime) : (0:ℝ)<p :=
  zero_lt_one.trans (primeCast_gt_one hp)

private theorem eulerDen_pos {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    0<1-(p:ℝ)^(-s) :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (primeCast_gt_one hp) (neg_neg_of_pos hs))

private theorem saddleDen_pos {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    0<(p:ℝ)^s-1 :=
  sub_pos.mpr (one_lt_rpow (primeCast_gt_one hp) hs)

/-- Exact logarithm of the finite product, for positive s. -/
theorem log_friableRealZeta_eq_sum (y : ℝ) {s : ℝ} (hs : 0<s) :
    log (friableRealZeta y s) = ∑ p ∈ saddlePrimes y, -(log (1-(p:ℝ)^(-s))) := by
  unfold friableRealZeta
  rw [log_prod (fun p hp => (inv_pos.mpr (eulerDen_pos (mem_saddlePrimes.mp hp).1 hs)).ne')]
  simp_rw [Real.log_inv]

private theorem log_factor_deriv {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t : ℝ => -(log (1-(p:ℝ)^(-t))))
      (-(log (p:ℝ)/((p:ℝ)^s-1))) s := by
  have hp0 := primeCast_pos hp
  have hd := (((hasDerivAt_id s).neg.const_rpow hp0).const_sub 1).log
    (eulerDen_pos hp hs).ne'
  convert hd.neg using 1
  · rfl
  · simp only [Pi.neg_apply,id_eq]
    rw [rpow_neg hp0.le]
    have hpow := (rpow_pos_of_pos hp0 s).ne'
    have hden := (saddleDen_pos hp hs).ne'
    field_simp [hpow,hden]

/-- The saddle sum is the negative first log derivative of actual ζ. -/
theorem hasDerivAt_log_friableRealZeta (y : ℝ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t : ℝ => log (friableRealZeta y t)) (-saddlePrimeSum y s) s := by
  have hd := HasDerivAt.fun_sum (u:=saddlePrimes y)
    (fun p hp => log_factor_deriv (mem_saddlePrimes.mp hp).1 hs)
  have hfun : (fun t => log (friableRealZeta y t)) =ᶠ[𝓝 s]
      (fun t => ∑ p ∈ saddlePrimes y, -(log (1-(p:ℝ)^(-t)))) :=
    (eventually_gt_nhds hs).mono (fun _ ht => log_friableRealZeta_eq_sum y ht)
  simpa only [saddlePrimeSum,Finset.sum_neg_distrib] using hd.congr_of_eventuallyEq hfun

/-- Actual φ₂(s,y), the second derivative of log ζ(s,y). -/
def friableSaddleVariance (y s : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, (log (p:ℝ))^2*(p:ℝ)^s/((p:ℝ)^s-1)^2

theorem friableSaddleVariance_pos {y s : ℝ} (hy : 2≤y) (hs : 0<s) :
    0<friableSaddleVariance y s := by
  apply Finset.sum_pos'
  · intro p hp
    have hp0 := primeCast_pos (mem_saddlePrimes.mp hp).1
    exact div_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hp0.le _)) (sq_nonneg _)
  · have hp : (2:ℕ)∈saddlePrimes y :=
      mem_saddlePrimes.mpr ⟨Nat.prime_two,by simpa using hy⟩
    refine ⟨2,hp,?_⟩
    have hl : 0<log (2:ℝ) := log_pos (by norm_num)
    have hd := saddleDen_pos Nat.prime_two hs
    exact div_pos (mul_pos (pow_pos hl _) (rpow_pos_of_pos (by norm_num) _)) (pow_pos hd _)

private theorem primeSum_term_deriv {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t : ℝ => log (p:ℝ)/((p:ℝ)^t-1))
      (-((log (p:ℝ))^2*(p:ℝ)^s/((p:ℝ)^s-1)^2)) s := by
  have hp0 := primeCast_pos hp
  have hd := (((hasDerivAt_id s).const_rpow hp0).sub_const 1).inv (saddleDen_pos hp hs).ne'
  convert hd.const_mul (log (p:ℝ)) using 1
  · funext t; simp only [id_eq,div_eq_mul_inv,Pi.inv_apply]
  · simp only [id_eq,mul_one]
    ring

/-- Exact derivative of the finite saddle sum. -/
theorem hasDerivAt_saddlePrimeSum (y : ℝ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (saddlePrimeSum y) (-friableSaddleVariance y s) s := by
  change HasDerivAt (fun t => ∑ p ∈ saddlePrimes y, log (p:ℝ)/((p:ℝ)^t-1))
    (-friableSaddleVariance y s) s
  simpa only [friableSaddleVariance,Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u:=saddlePrimes y)
      (fun p hp => primeSum_term_deriv (mem_saddlePrimes.mp hp).1 hs))

/-- The logarithm of x^s ζ(s,y), before the Gaussian prefactor. -/
def friableLogSaddleNumerator (x y s : ℝ) : ℝ :=
  s*log x + log (friableRealZeta y s)

theorem hasDerivAt_friableLogSaddleNumerator (x y : ℝ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (friableLogSaddleNumerator x y) (log x-saddlePrimeSum y s) s := by
  change HasDerivAt ((fun t => t*log x) + (fun t => log (friableRealZeta y t)))
    (log x-saddlePrimeSum y s) s
  simpa only [id_eq,one_mul,sub_eq_add_neg] using
    (((hasDerivAt_id s).mul_const (log x)).add (hasDerivAt_log_friableRealZeta y hs))

/-- The exact saddle parameter makes the first derivative vanish in
the optimized Rankin numerator. -/
theorem hasDerivAt_friableLogSaddleNumerator_saddle {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    HasDerivAt (friableLogSaddleNumerator x y) 0 (smoothSaddle x y) := by
  obtain ⟨ha,he⟩ := smoothSaddle_spec hx hy
  simpa only [he,sub_self] using hasDerivAt_friableLogSaddleNumerator x y ha

/-- The source saddle indeed minimizes the logarithm of the actual
Rankin numerator on positive real exponents. -/
theorem friableLogSaddleNumerator_min {x y s : ℝ}
    (hx : 1<x) (hy : 2≤y) (hs : 0<s) :
    friableLogSaddleNumerator x y (smoothSaddle x y) ≤ friableLogSaddleNumerator x y s := by
  let a := smoothSaddle x y
  let f := friableLogSaddleNumerator x y
  obtain ⟨ha,he⟩ := smoothSaddle_spec hx hy
  have hδ (t : ℝ) (ht : 0<t) : HasDerivAt f (log x-saddlePrimeSum y t) t :=
    hasDerivAt_friableLogSaddleNumerator x y ht
  have had := (saddlePrimeSum_strictAntiOn hy).antitoneOn
  change f a ≤ f s
  rcases le_total s a with hsa | has
  · have hh : AntitoneOn f (Set.Icc s a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t ht
        exact (hδ t (hs.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hδ t (hs.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hh := interior_subset ht
        have hpos : 0<t := hs.trans_le hh.1
        rw [(hδ t hpos).deriv,← he]
        exact sub_nonpos.mpr (had hpos ha hh.2)
    exact hh ⟨le_rfl,hsa⟩ ⟨hsa,le_rfl⟩ hsa
  · have hh : MonotoneOn f (Set.Icc a s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht
        exact (hδ t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hδ t (ha.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hh := interior_subset ht
        have hpos : 0<t := ha.trans_le hh.1
        rw [(hδ t hpos).deriv,← he]
        exact sub_nonneg.mpr (had ha hpos hh.1)
    exact hh ⟨le_rfl,has⟩ ⟨has,le_rfl⟩ has

/-- The actual optimized Rankin upper bound at the positive root. -/
theorem friableCountReal_le_saddle_rankin {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    friableCountReal x y ≤ x^(smoothSaddle x y)*friableRealZeta y (smoothSaddle x y) :=
  friableCountReal_le_rankin (zero_lt_one.trans hx) (smoothSaddle_spec hx hy).1

end
end Patience.Sharp
