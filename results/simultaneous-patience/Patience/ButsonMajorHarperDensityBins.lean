module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The geometric bin estimate in Harper Lemma 1, Appendix A.1

This is the numerical step after inserting the actual log-free
density bound. It does not imply the density bound itself. -/

@[expose] public section
namespace Patience.Sharp
open Real Finset
noncomputable section

theorem smoothHarperDensityBins_geometric {X Q ε a : ℝ}
    (hX : 1<X) (hQ : 1≤Q) (hXQ : Q≤X^((1/60):ℝ))
    (hε : 0<ε) (ha : 0<a) (hεX : a≤ε*log X)
    (S : Finset ℕ) (hS : ∀ k∈S, 1≤k) :
    ∑ k ∈ S, X^(-ε*(k:ℝ))*Q^(3*ε*((k:ℝ)+1)) ≤
      X^(-(9/10:ℝ)*ε)/(1-exp (-(9/10:ℝ)*a)) := by
  let r := X^(-(9/10:ℝ)*ε)
  let R := exp (-(9/10:ℝ)*a)
  have hX₀ : 0<X := zero_lt_one.trans hX
  have hr : 0<r := rpow_pos_of_pos hX₀ _
  have hR₁ : R<1 := by unfold R; exact exp_lt_one_iff.mpr (by linarith)
  have hrR : r≤R := by
    unfold r R
    rw [rpow_def_of_pos hX₀]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hεX (show (0:ℝ)≤9/10 by norm_num)]
  have h₁ (k : ℕ) (hk : k∈S) : X^(-ε*(k:ℝ))*Q^(3*ε*((k:ℝ)+1))≤r^k := by
    have hk₁ : (1:ℝ)≤k := by exact_mod_cast hS k hk
    have hP := rpow_le_rpow (zero_le_one.trans hQ) hXQ
      (show 0≤3*ε*((k:ℝ)+1) by positivity)
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
    rw [← rpow_mul hX₀.le,← rpow_add hX₀,← rpow_mul_natCast hX₀.le]
    apply rpow_le_rpow_of_exponent_le hX.le
    nlinarith only [mul_le_mul_of_nonneg_left hk₁ hε.le]
  have hReindex : (∑ k ∈ S,r^k) = ∑ k ∈ S.image (fun k => k-1), r*r^k := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      have he : k-1+1=k := Nat.sub_add_cancel (hS k hk)
      calc
        r^k = r^(k-1+1) := congrArg (fun n : ℕ => r^n) he.symm
        _ = _ := by rw [pow_succ,mul_comm]
    · intro i hi j hj hij
      change i-1=j-1 at hij
      have := hS i hi
      have := hS j hj
      omega
  have hg := summable_geometric_of_lt_one (exp_nonneg _) hR₁
  calc
    _ ≤ ∑ k ∈ S,r^k := Finset.sum_le_sum h₁
    _ = ∑ k ∈ S.image (fun k => k-1),r*r^k := hReindex
    _ ≤ ∑ k ∈ S.image (fun k => k-1),r*R^k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le hrR _) hr.le
    _ ≤ ∑' k : ℕ,r*R^k := (hg.mul_left r).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by
      rw [hg.tsum_mul_left,tsum_geometric_of_lt_one (exp_nonneg _) hR₁]
      unfold r
      rfl

end
end Patience.Sharp
