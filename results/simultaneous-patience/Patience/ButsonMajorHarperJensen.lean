module
public import Patience.ButsonMajorHarperZeroResidue
public import Mathlib.Analysis.Complex.JensenFormula
public import Patience.ButsonMinorPointCharacterWedgeMellin

/-! # The actual local Jensen count for a Dirichlet L-function

The center 2+it has a uniform nonzero lower bound from its genuine
Möbius reciprocal series. Jensen then bounds its actual analytic
divisor on a fixed disk by the logarithm of its outer growth bound.
A uniform outer growth estimate is separate. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set Metric MeromorphicOn Finset
open scoped ArithmeticFunction.Moebius LSeries.notation
noncomputable section

set_option maxHeartbeats 800000 in
/-- Uniform genuine L-function lower bound on the vertical line Re=2. -/
theorem smoothHarper_LFunction_two_norm_lower :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (t : ℝ),
      c≤‖χ.LFunction ((2:ℂ)+(t:ℂ)*I)‖ := by
  let G (n : ℕ) := ‖LSeries.term (fun _ => (1:ℂ)) (2:ℂ) n‖
  let B := 1+∑' n, G n
  have hB : 0<B := by unfold B; exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => norm_nonneg _)
  refine ⟨1/B,one_div_pos.mpr hB,?_⟩
  intro m _ χ t
  let s := (2:ℂ)+(t:ℂ)*I
  have hs : s.re=2 := by simp [s,Complex.mul_re]
  have hs' : 1<s.re := by rw [hs]; norm_num
  have hG : Summable G :=
    (LSeriesSummable_one_iff.mpr (by norm_num :
      1<(2:ℂ).re)).norm
  let a : ℕ→ℂ := ↗χ * ↗μ
  have ha : LSeriesSummable a s := χ.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs')
  have hn (n : ℕ) : ‖a n‖≤1 := by
    change ‖χ (n:ZMod m)*(ArithmeticFunction.moebius n:ℂ)‖≤1
    rw [norm_mul,Complex.norm_intCast]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (χ.norm_le_one _)).trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))
  have hM : ‖LSeries a s‖≤B := by
    unfold LSeries
    refine (norm_tsum_le_tsum_norm ha.norm).trans ((ha.norm.tsum_le_tsum ?_ hG).trans ?_)
    · intro n
      refine (LSeries.norm_term_le (f:=a) (g:=fun _ => (1:ℂ)) (n:=n) s (show ‖a n‖≤‖(1:ℂ)‖ by simpa only [norm_one] using hn n)).trans ?_
      exact LSeries.norm_term_le_of_re_le_re (fun _ => (1:ℂ)) (by rw [hs]; norm_num) n
    · exact le_add_of_nonneg_left zero_le_one
  have hInv := DirichletCharacter.LSeries.mul_mu_eq_one χ hs'
  change LSeries ↗χ s*LSeries a s=1 at hInv
  rw [← χ.LFunction_eq_LSeries hs'] at hInv
  have h1 : 1≤‖χ.LFunction s‖*B := by
    calc
      _ = ‖χ.LFunction s‖*‖LSeries a s‖ := by rw [← norm_mul,hInv,norm_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
  exact (div_le_iff₀ hB).mpr h1

/-- Actual zero count with multiplicities for a fixed disk around 2+it.
Any uniform outer size bound can be fed directly into this source step. -/
theorem smoothHarper_LFunction_Jensen_count :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
      ∀ (t M : ℝ), 1≤M →
      (∀ z∈sphere ((2:ℂ)+(t:ℂ)*I) (31/16), ‖χ.LFunction z‖≤M) →
        (∑ᶠ w, divisor χ.LFunction (closedBall ((2:ℂ)+(t:ℂ)*I) (15/8)) w) ≤
          Real.log (M/c)/Real.log ((31/16)/(15/8)) := by
  obtain ⟨c,hc,hcL⟩ := smoothHarper_LFunction_two_norm_lower
  refine ⟨c,hc,?_⟩
  intro m _ χ hχ t M hM hOuter
  let z := (2:ℂ)+(t:ℂ)*I
  have hL := hcL m χ t
  have hL₀ : 0<‖χ.LFunction z‖ := hc.trans_le hL
  have hAn : AnalyticOnNhd ℂ χ.LFunction (closedBall z |(31/16:ℝ)|) :=
    fun w _ => (χ.differentiable_LFunction hχ).analyticAt w
  have hOuter' : ∀ w∈sphere z |(31/16:ℝ)|, ‖χ.LFunction w‖≤M := by
    simpa only [abs_of_nonneg (show (0:ℝ)≤31/16 by norm_num)] using hOuter
  have H := hAn.sum_divisor_le (r:=15/8) (R:=31/16)
    (by norm_num) (by norm_num) hM (norm_pos_iff.mp hL₀) hOuter'
  rw [abs_of_nonneg (show (0:ℝ)≤15/8 by norm_num)] at H
  refine H.trans (div_le_div_of_nonneg_right ?_ (log_nonneg (by norm_num)))
  exact Real.log_le_log (div_pos (by linarith) hL₀)
    (div_le_div_of_nonneg_left (by linarith) hc hL)

/-- The actual local log-sized zero count in the right half of the
critical strip. The bound uses the proved Mellin growth, not a
growth hypothesis. -/
theorem smoothHarper_LFunction_local_zero_count :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
      ∀ t : ℝ,
        (∑ᶠ w, divisor χ.LFunction (closedBall ((2:ℂ)+(t:ℂ)*I) (15/8)) w) ≤
          Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/Real.log ((31/16)/(15/8)) := by
  obtain ⟨c,hc,hJ⟩ := smoothHarper_LFunction_Jensen_count
  refine ⟨c,hc,?_⟩
  intro m _ χ hχ t
  let z := (2:ℂ)+(t:ℂ)*I
  let M := 16*((m:ℝ)+1)*(|t|+4)
  have hm : 0≤(m:ℝ) := by positivity
  have hM : 1≤M := by unfold M; nlinarith [abs_nonneg t]
  apply hJ m χ hχ t M hM
  intro w hw
  have hz : z.re=2 := by simp [z,Complex.mul_re]
  have hW : ‖w-z‖=31/16 := by
    exact (dist_eq_norm _ _).symm.trans (mem_sphere.mp hw)
  have hL : (1/16:ℝ)≤w.re := by
    have h := Complex.abs_re_le_norm (w-z)
    rw [hW,sub_re,hz] at h
    linarith [(abs_le.mp h).1]
  have hZn : ‖z‖≤2+|t| := by
    unfold z
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  have hWn : ‖w‖≤|t|+4 := by
    calc
      _ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
      _ ≤ _ := by rw [hW]; linarith
  have h := smoothCharacterLFunction_norm_le_mellin χ hχ ((by norm_num : (0:ℝ)<1/16).trans_le hL)
  refine h.trans ?_
  calc
    _ ≤ ((m:ℝ)+1)*(|t|+4)/(1/16) := by
      apply div_le_div₀ (by positivity) _ (by norm_num) hL
      exact mul_le_mul_of_nonneg_left hWn (by positivity)
    _ = M := by unfold M; ring

/-- Count the actual zeros (with their genuine multiplicities) in the
right-hand half of a unit band of the critical strip. -/
theorem smoothHarper_LFunction_right_band_multiplicity :
    ∃ c : ℝ, 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ≠1 →
      ∀ (t : ℝ) (S : Finset ℂ),
        (∀ w∈S, (1/2:ℝ)≤w.re ∧ w.re≤1 ∧ |w.im-t|≤1) →
        ((∑ w ∈ S, analyticOrderNatAt χ.LFunction w : ℕ):ℝ) ≤
          Real.log (16*((m:ℝ)+1)*(|t|+4)/c)/Real.log ((31/16)/(15/8)) := by
  classical
  obtain ⟨c,hc,hJ⟩ := smoothHarper_LFunction_local_zero_count
  refine ⟨c,hc,?_⟩
  intro m _ χ hχ t S hBand
  let z := (2:ℂ)+(t:ℂ)*I
  let K := closedBall z (15/8)
  let D := divisor χ.LFunction K
  have hAn : AnalyticOnNhd ℂ χ.LFunction K :=
    fun w _ => (χ.differentiable_LFunction hχ).analyticAt w
  have hNon (w : ℂ) : 0≤D w := hAn.divisor_nonneg w
  have hS (w : ℂ) (hw : w∈S) : w∈K := by
    obtain ⟨h₁,h₂,h₃⟩ := hBand w hw
    have hre : (w-z).re=w.re-2 := by simp [z,Complex.sub_re,Complex.mul_re]
    have him : (w-z).im=w.im-t := by simp [z,Complex.sub_im,Complex.mul_im]
    have hQ : ‖w-z‖^2=(w.re-2)^2+(w.im-t)^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      change (w-z).re*(w-z).re+(w-z).im*(w-z).im=_
      rw [hre,him]
      ring
    have hRe : |w.re-2|≤3/2 := by rw [abs_of_nonpos (by linarith)]; linarith
    have hSqRe := pow_le_pow_left₀ (abs_nonneg _) hRe 2
    have hSqIm := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at hSqRe hSqIm
    change dist w z≤15/8
    rw [dist_eq_norm]
    nlinarith only [hQ,hSqRe,hSqIm,norm_nonneg (w-z)]
  have hM (w : ℂ) (hw : w∈S) : (analyticOrderNatAt χ.LFunction w:ℤ)=D w := by
    rw [show D w=divisor χ.LFunction K w from rfl,hAn.divisor_apply (hS w hw)]
    unfold analyticOrderNatAt
    cases analyticOrderAt χ.LFunction w <;> simp
  have hSupp := D.finiteSupport (show IsCompact K from isCompact_closedBall z (15/8))
  let U := S∪hSupp.toFinset
  have hDU : Function.support D ⊆ (U:Set ℂ) := by
    intro w hw
    exact mem_union.mpr (Or.inr (hSupp.mem_toFinset.mpr hw))
  have hsum : (∑ w ∈ S, (analyticOrderNatAt χ.LFunction w:ℤ))≤∑ᶠ w,D w := by
    rw [finsum_eq_sum_of_support_subset _ hDU]
    have hh : (∑ w ∈ S, (analyticOrderNatAt χ.LFunction w:ℤ))=∑ w ∈ S,D w :=
      Finset.sum_congr rfl hM
    rw [hh]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_union_left : S⊆U)
      fun w _ _ => hNon w
  have hcast : ((∑ w ∈ S, analyticOrderNatAt χ.LFunction w : ℕ):ℝ)≤
      ((∑ᶠ w,D w : ℤ):ℝ) := by exact_mod_cast hsum
  exact hcast.trans (hJ m χ hχ t)

end
end Patience.Sharp
