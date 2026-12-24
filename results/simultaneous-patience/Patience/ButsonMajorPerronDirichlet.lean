module
public import Patience.ButsonMajorPerronKernel

/-! # Absolute Dirichlet convergence of the actual finite Euler product

This is the precise Dirichlet series used in the Hildebrand–Tenenbaum
truncated Perron formula (4.5) and Drappeau–Shao Proposition 4.5. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem smoothPerronGeo_mul {m n : ℕ} (hm : 0<m) (hn : 0<n) (z : ℂ) :
    smoothPerronGeo (m*n) z = smoothPerronGeo m z*smoothPerronGeo n z := by
  unfold smoothPerronGeo
  rw [Nat.cast_mul,log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
    Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem smoothPerronGeo_pow {p : ℕ} (hp : 0<p) (n : ℕ) (z : ℂ) :
    smoothPerronGeo (p^n) z = (smoothPerronGeo p z)^n := by
  induction n with
  | zero => simp [smoothPerronGeo]
  | succ n ih => rw [pow_succ,smoothPerronGeo_mul (Nat.pow_pos hp) hp,ih,pow_succ]

/-- The series over all positive integers supported on primes ≤y
converges to the actual complex finite Euler product for every Re(s)>0. -/
theorem hasSum_smoothPerronEuler (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasSum (fun n : Nat.factoredNumbers (saddlePrimes y) => smoothPerronGeo n.val z)
      (smoothPerronEuler y z) := by
  let f (n : ℕ) := if n=0 then 0 else smoothPerronGeo n z
  have hf₁ : f 1=1 := by simp [f,smoothPerronGeo]
  have hmul {m n : ℕ} (_h : m.Coprime n) : f (m*n)=f m*f n := by
    by_cases hm : m=0
    · simp [hm,f]
    by_cases hn : n=0
    · simp [hn,f]
    simp only [f,ite_eq_right hm,ite_eq_right hn,ite_eq_right (mul_ne_zero hm hn)]
    exact smoothPerronGeo_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) z
  have hgeo {p : ℕ} (hp : p.Prime) (n : ℕ) : f (p^n)=(smoothPerronGeo p z)^n := by
    simp only [f,ite_eq_right (pow_ne_zero _ hp.ne_zero),smoothPerronGeo_pow hp.pos]
  have hsumm {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    simpa only [hgeo hp,norm_pow] using summable_geometric_of_lt_one (norm_nonneg _)
      (smoothPerronGeo_norm_lt_one hp hz)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf₁ @hmul @hsumm (saddlePrimes y)).2
  have hfilter : (saddlePrimes y).filter Nat.Prime = saddlePrimes y :=
    Finset.filter_true_of_mem (fun p hp => (mem_saddlePrimes.mp hp).1)
  rw [hfilter] at h
  have hmul' : (∏ p ∈ saddlePrimes y, ∑' n : ℕ, f (p^n)) = smoothPerronEuler y z := by
    unfold smoothPerronEuler
    apply Finset.prod_congr rfl
    intro p hp
    have hpr := (mem_saddlePrimes.mp hp).1
    simp only [hgeo hpr]
    exact tsum_geometric_of_norm_lt_one (smoothPerronGeo_norm_lt_one hpr hz)
  rw [hmul'] at h
  convert h using 1
  ext n
  have hn := (Nat.mem_factoredNumbers.mp n.property).1
  simp only [f,ite_eq_right hn]

/-- All positive-support terms have the exact norm of the real Dirichlet
series on the same vertical line. -/
theorem hasSum_smoothPerronEuler_norm (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasSum (fun n : Nat.factoredNumbers (saddlePrimes y) => ‖smoothPerronGeo n.val z‖)
      (friableRealZeta y z.re) := by
  convert hasSum_friableRealZeta y hz using 1
  ext n
  have hn : n.val≠0 := (Nat.mem_factoredNumbers.mp n.property).1
  have hn' : (0:ℝ)<n.val := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos hn']
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_comm _ _

end
end Patience.Sharp
