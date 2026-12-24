module
public import Patience.ButsonToOrders
public import Patience.ButsonShortIntervalIteratedLogs
public import Patience.SharpInputs
/-! # A backward interval of binary-logarithmic width
The only number-theoretic premise at this endpoint is the explicit
three-smooth-summand consequence of Drappeau–Shao, not a Hadamard-order
hypothesis. Shift back by twice the digit length before using the forward
bound, normalize the rational sign matrix, and return the actual table.
-/
@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

theorem shortOrders_of_threeLogSmooth {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀) : ShortOrders := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (ButsonTowers.ShortIntervalBound.iterated_log_gap smooth 1 (ε:=1) (by norm_num))
  refine ⟨2,max (2^128) (2*(⌈b⌉₊+2)),?_⟩
  intro x hx
  let K := Profile.widthLog x
  let y := x-2*K
  have hn := (le_max_left ..).trans hx
  have hb' := (le_max_right ..).trans hx
  have hK4 : 4≤K := by
    have hd := (Profile.large_guard x hn).1; dsimp [K,Profile.widthLog]; omega
  have hK2 : K^2≤x := by exact_mod_cast (Profile.length_control x hn).2.2.2.2
  have h4K : 4*K≤x := by nlinarith only [Nat.mul_le_mul_right K hK4,hK2]
  have hy : 2*K+y=x := by dsimp [y]; omega
  have hby : b≤y := (Nat.le_ceil b).trans (by exact_mod_cast (by omega : ⌈b⌉₊≤y))
  obtain ⟨n,hH,hyn,hg⟩ := hb (y:ℝ) hby
  simp only [Function.iterate_one,Real.rpow_one] at hg
  have hypos : 0<(y:ℝ) := by exact_mod_cast (by omega : 0<y)
  have h2 : (y:ℝ)≤(2:ℝ)^K := by
    exact_mod_cast (show y≤2^K from (by omega : y≤x).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hypos h2
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl
  have hnup : n≤x := by
    have h := hg.trans hl
    have hxy : (2:ℝ)*K+y=x := by exact_mod_cast hy
    exact_mod_cast (show (n:ℝ)≤x by linarith only [h,hxy,Nat.cast_nonneg (α:=ℝ) K])
  have hnlo : y<n := by exact_mod_cast hyn
  exact ⟨n,available_of_rational_hadamard hH,hnup,by change x-n≤2*K; omega⟩

end
end Patience.Sharp
