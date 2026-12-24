module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The classical subpolynomial divisor-count estimate used in the
Bourgain truncated-divisor moment argument. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem succ_le_const_pow_mul {b : ℝ} (hb : 1<b) (k : ℕ) :
    (k:ℝ)+1 ≤ (b/(b-1))*b^k := by
  have hg : 0<b-1 := sub_pos.mpr hb
  have hs : (k:ℝ)+1 ≤ ∑ j ∈ range (k+1), b^j := by
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
      (sum_le_sum (s:=range (k+1)) (fun j _ => one_le_pow₀ hb.le : ∀ j∈range (k+1), (1:ℝ)≤b^j))
  refine hs.trans ?_
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hg).2
  rw [geom_sum_mul,pow_succ]
  linarith

private theorem prod_rpow_positive_le (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i∈s, 0≤f i) (ε : ℝ) :
    (∏ i∈s, f i^ε) = (∏ i∈s, f i)^ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat,Finset.prod_insert hat,ih (fun i hi => h i (mem_insert_of_mem hi))]
    rw [Real.mul_rpow (h a (mem_insert_self ..))
      (Finset.prod_nonneg (fun i hi => h i (mem_insert_of_mem hi)))]

/-- The actual number of divisors of a positive integer is uniformly
Oε(n^ε). Large primes absorb their own exponent factor; the remaining
finite exceptional primes contribute only to the constant. -/
theorem natural_divisor_count_rpow_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card : ℝ) ≤ C*(n:ℝ)^ε := by
  classical
  let b := (2:ℝ)^ε
  let K := b/(b-1)
  let M := ⌈(2:ℝ)^ε⁻¹⌉₊
  have hb : 1<b := one_lt_rpow (by norm_num) hε
  have hK : 1≤K := (le_div_iff₀ (sub_pos.mpr hb)).2 (by linarith)
  refine ⟨K^(M+1),one_le_pow₀ hK,?_⟩
  intro n hn
  let U := n.primeFactors
  let a := n.factorization
  let w (p : ℕ) : ℝ := if p≤M then K else 1
  have hbase (p : ℕ) (hp : p∈U) : (2:ℝ)≤p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hlocal (p : ℕ) (hp : p∈U) : (a p:ℝ)+1 ≤ w p * (((p:ℝ)^(a p:ℕ))^ε) := by
    have hpos := (by norm_num : (0:ℝ)≤2).trans (hbase p hp)
    rw [←Real.rpow_natCast (p:ℝ) (a p), ←Real.rpow_mul hpos, mul_comm (a p:ℝ) ε,
      Real.rpow_mul hpos,Real.rpow_natCast]
    by_cases hm : p≤M
    · simp only [w,ite_eq_left hm]
      refine (succ_le_const_pow_mul hb (a p)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) (Real.rpow_le_rpow (by norm_num)
        (hbase p hp) hε.le) _
    · simp only [w,ite_eq_right hm,one_mul]
      have hh : (2:ℝ)^ε⁻¹≤p := (Nat.le_ceil _).trans (by exact_mod_cast (le_of_lt (lt_of_not_ge hm)))
      have hp2 : (2:ℝ)≤(p:ℝ)^ε := by
        have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hh hε.le
        rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2), inv_mul_cancel₀ hε.ne', Real.rpow_one] at hh'
        exact hh'
      have htwo : (a p:ℝ)+1≤(2:ℝ)^(a p) := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a p)))
      exact htwo.trans (pow_le_pow_left₀ (by norm_num) hp2 _)
  have hweights : (∏ p∈U, w p)≤K^(M+1) := by
    rw [←Finset.prod_filter_mul_prod_filter_not U (fun p => p≤M) w]
    have he : (∏ p ∈ U.filter (fun p => ¬p≤M), w p)=1 := by
      apply Finset.prod_eq_one
      intro p hp
      exact ite_eq_right (Finset.mem_filter.mp hp).2
    have hw : (∏ p ∈ U.filter (fun p => p≤M), w p)=K^((U.filter (fun p => p≤M)).card) := by
      rw [←Finset.prod_const]
      exact Finset.prod_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
    rw [he,mul_one,hw]
    have hs : U.filter (fun p => p≤M) ⊆ Finset.range (M+1) :=
      fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
    exact pow_le_pow_right₀ hK (by simpa only [Finset.card_range] using Finset.card_le_card hs)
  have hnprod : (∏ p∈U, (p:ℝ)^(a p))=(n:ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    (n.divisors.card:ℝ) = ∏ p∈U, ((a p:ℝ)+1) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p∈U, w p * (((p:ℝ)^(a p:ℕ))^ε) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hlocal
    _ = (∏ p∈U, w p)*(n:ℝ)^ε := by
      rw [Finset.prod_mul_distrib,prod_rpow_positive_le U _ (fun p _ => by positivity),hnprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hweights (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end
end Patience.Sharp
