module
public import Patience.PrimitiveMinorBasis
public import Patience.UpperDet
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! # Prefix-observable exceptional prime lists (§4)

Rows in a prefix matrix index the exposed columns of the source matrix. The list
depends only on these integers; it is unchanged by every possible continuation. -/

namespace Patience.Primitive
open Matrix

/-- Distinct prime divisors contribute a factor at least 2 each. -/
public theorem prime_factor_count (n : ℕ) (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n := by
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- In particular a nonzero integral minor of logarithmic size ≤ b has at most
b/log(2) possible prime divisors, with no probabilistic assumption. -/
public theorem prime_factor_count_log {n : ℤ} (hn : n ≠ 0) :
    (n.natAbs.primeFactors.card:ℝ)*Real.log 2 ≤ Real.log (n.natAbs:ℝ) := by
  have h := prime_factor_count n.natAbs (mt Int.natAbs_eq_zero.mp hn)
  have h' : (2:ℝ)^n.natAbs.primeFactors.card ≤ (n.natAbs:ℝ) := by exact_mod_cast h
  simpa [Real.log_pow] using Real.log_le_log (by positivity) h'

/-- The list computed from the observed prefix, regardless of how subsequent
columns turn out. If there is no nonzero minor we do not assert completeness. -/
@[expose] public noncomputable def prefixPrimes {r h : ℕ} (U : Matrix (Fin r) (Fin h) ℤ) : Finset ℕ :=
  if e : ∃ f : Fin r ↪ Fin h, (U.submatrix id f).det ≠ 0 then
    (U.submatrix id e.choose).det.natAbs.primeFactors else ∅

private theorem prefix_minor {r h : ℕ} (U : Matrix (Fin r) (Fin h) ℤ)
    (hr : (U.map (Int.castRingHom ℝ)).rank = r) :
    ∃ f : Fin r ↪ Fin h, (U.submatrix id f).det ≠ 0 := by
  obtain ⟨f,hf⟩ := exists_nonsingular_minor (U.map (Int.castRingHom ℝ)) hr
  refine ⟨f,fun he => hf ?_⟩
  rw [← (Int.castRingHom ℝ).map_det_submatrix U id f,he,map_zero]

/-- Every prime witnessing a rank deficit is on the deterministic prefix list,
provided the prefix itself, not a later matrix, has real full rank. -/
public theorem rank_loss_prime_mem {r h p : ℕ} [hp : Fact p.Prime]
    (U : Matrix (Fin r) (Fin h) ℤ) (hr : (U.map (Int.castRingHom ℝ)).rank = r)
    (hloss : (U.map (Int.castRingHom (ZMod p))).rank < r) : p ∈ prefixPrimes U := by
  let he := prefix_minor U hr
  simp only [prefixPrimes,dite_eq_left he]
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp.out,?_,mt Int.natAbs_eq_zero.mp he.choose_spec⟩
  have hz : ((U.map (Int.castRingHom (ZMod p))).submatrix id he.choose).det = 0 := by
    by_contra hn
    have hle := (U.map (Int.castRingHom (ZMod p))).rank_submatrix_le id he.choose
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hle
    omega
  rw [← (Int.castRingHom (ZMod p)).map_det_submatrix] at hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  exact Int.natCast_dvd.mp hd

/-- Quantitative prefix-cardinality bound; its hypothesis is on individual entries,
not on determinants or an unobserved set of primes. -/
public theorem prefix_list_log_budget {r h : ℕ} (U : Matrix (Fin r) (Fin h) ℤ)
    (H : ℝ) (hH : 0 ≤ H) (hrh : (r:ℝ) ≤ Real.exp (2*H))
    (hU : ∀ i j, |(U i j:ℝ)| ≤ Real.exp (20*H)) :
    ((prefixPrimes U).card:ℝ)*Real.log 2 ≤ 21*H*r := by
  classical
  by_cases he : ∃ f : Fin r ↪ Fin h, (U.submatrix id f).det ≠ 0
  · let A := U.submatrix id he.choose
    let M := A.map (Int.castRingHom ℝ)
    have hdet := Patience.Upper.abs_det_le_col_lengths M
    have hsq (j : Fin r) : ∑ i, (M i j)^2 ≤ (Real.exp (21*H))^2 := by
      calc
        _ ≤ ∑ _i : Fin r, (Real.exp (20*H))^2 := by
          apply Finset.sum_le_sum; intro i _
          apply sq_le_sq.mpr
          rw [abs_of_pos (Real.exp_pos (20*H))]
          exact hU i (he.choose j)
        _ = (r:ℝ)*(Real.exp (20*H))^2 := by simp
        _ ≤ Real.exp (2*H)*(Real.exp (20*H))^2 := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add]; congr 1; ring
    have hbound : |M.det| ≤ (Real.exp (21*H))^r := hdet.trans (by
      have hg : (∏ j, Real.sqrt (∑ i, (M i j)^2)) ≤ ∏ _j : Fin r, Real.exp (21*H) :=
        Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
          (fun j _ => (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (hsq j))
      simpa using hg)
    have hem : (Int.castRingHom ℝ) A.det = M.det := (Int.castRingHom ℝ).map_det A
    have hh : (A.det.natAbs:ℝ) = |M.det| := by
      rw [← hem]; change _ = |(A.det:ℝ)|
      rw [← Int.cast_abs,← Int.natCast_natAbs]; simp
    have hn : A.det ≠ 0 := he.choose_spec
    have hpos : 0 < (A.det.natAbs:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Int.natAbs_eq_zero.mp hn)
    have hlog := Real.log_le_log hpos (hh.trans_le hbound)
    rw [Real.log_pow,Real.log_exp] at hlog
    simpa [prefixPrimes,he,A,mul_comm,mul_left_comm] using (prime_factor_count_log hn).trans hlog
  · simp only [prefixPrimes,dite_eq_right he,Finset.card_empty,Nat.cast_zero,zero_mul]
    positivity

/-- For the actual source-regime alphabets, membership and the source's cubic
cardinality budget hold for the same prefix-observable list. -/
public theorem prefix_prime_budget {r h q : ℕ} (hh : 42 ≤ h) (hrh : r ≤ h)
    (hq : 0 < q) (hlq : Real.log q ≤ h) (U : Matrix (Fin r) (Fin h) ℤ)
    (hU : ∀ i j, (U i j).natAbs ≤ max q (h^20)) :
    (prefixPrimes U).card ≤ h^3 := by
  have hhr : (42:ℝ) ≤ h := by exact_mod_cast hh
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hrhr : (r:ℝ) ≤ h := by exact_mod_cast hrh
  have he : (h:ℝ) ≤ Real.exp h := by linarith [Real.add_one_le_exp (h:ℝ)]
  have hmax : ((max q (h^20):ℕ):ℝ) ≤ Real.exp (20*(h:ℝ)) := by
    push_cast
    apply max_le
    · rw [← Real.log_le_iff_le_exp hqr]; linarith
    · rw [show 20*(h:ℝ)=(20:ℕ)*(h:ℝ) by norm_num,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) he _
  have habs (i j) : |(U i j:ℝ)| ≤ Real.exp (20*(h:ℝ)) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact (Nat.cast_le.mpr (hU i j)).trans hmax
  have hl := prefix_list_log_budget U (h:ℝ) (Nat.cast_nonneg _)
    (hrhr.trans (he.trans (Real.exp_le_exp.mpr (by linarith)))) habs
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1; norm_num
  have hcard : ((prefixPrimes U).card:ℝ) ≤ (h:ℝ)^3 := by
    calc
      _ ≤ 2*(21*(h:ℝ)*r) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (prefixPrimes U).card) (sub_nonneg.mpr hlog)]
      _ ≤ 42*(h:ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sub_nonneg.mpr hrhr)]
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (h:ℝ)) (sub_nonneg.mpr hhr)]
  exact_mod_cast hcard

end Patience.Primitive
