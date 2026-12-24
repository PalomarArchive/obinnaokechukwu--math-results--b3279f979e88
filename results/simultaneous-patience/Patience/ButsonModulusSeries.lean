module
public import Patience.ButsonModulusConductor
public import Patience.ButsonEulerUniformBounds
public import Mathlib.NumberTheory.EulerProduct.Basic

/-! # Equality of the actual singular series and Euler product

Source: Lemma 8.8 and Appendix (A.1), k=1, s=3. Absolute convergence
is derived before invoking Mathlib's multiplicative Euler-product theorem.
The finite smooth-number product for the norm is uniformly bounded using
the same geometric bounds as the checked prime-power tails. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

private theorem sum_le_subtype_tsum {ι : Type*} (s : Set ι) (u : Finset ι)
    (f : ι → ℝ) (h : ∀ x ∈ u, x ∈ s)
    (hs : Summable (fun x : s => f x)) (hn : ∀ x, 0≤f x) :
    (∑ x ∈ u, f x) ≤ ∑' x : s, f x := by
  let emb : {x // x ∈ u} ↪ s := ⟨fun x => ⟨x.val,h x.val x.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : s => z.val) he)⟩
  have he : (∑ x ∈ u.attach.map emb, f x.val) = ∑ x ∈ u, f x := by
    rw [sum_map]
    exact Finset.sum_attach u f
  rw [← he]
  exact hs.sum_le_tsum _ (fun x _ => hn x)

private theorem norm_conductor_prime_sum_bound {p : ℕ} (hp : p.Prime)
    (N : ℕ) {α : ℝ} (ha : 2/3<α) (ha1 : α≤1) (y : ℝ) :
    (∑' j : ℕ, ‖smoothModulusConductor (p^j) N α y‖) ≤ 1 + localUniformDeviation α p := by
  have hs : Summable (fun j : ℕ => ‖smoothModulusConductor (p^j) N α y‖) := by
    apply (summable_nat_add_iff 1).1
    simpa only [smoothModulusConductor_prime_pow hp] using
      localConductorTail_abs_summable hp N (by linarith) ha1 y
  rw [hs.tsum_eq_zero_add,pow_zero,smoothModulusConductor_one,norm_one]
  apply add_le_add_right
  simp_rw [smoothModulusConductor_prime_pow hp]
  have hb := localConductorTail_tsum_norm_le hp 0 N (by linarith : 1/3<α) ha1 y
  have hx : (p:ℝ)^(1-3*α) ≤ (2:ℝ)^(1-3*α) :=
    rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  have hd : 0 < 1-(2:ℝ)^(1-3*α) :=
    sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  calc
    _ ≤ 8 * (p:ℝ)^(1-3*α) / (1-(p:ℝ)^(1-3*α)) := by
      simpa only [zero_add,pow_one,add_comm 1] using hb
    _ ≤ 8 * (p:ℝ)^(1-3*α) / (1-(2:ℝ)^(1-3*α)) :=
      div_le_div_of_nonneg_left (by positivity) hd (by linarith)
    _ = _ := by unfold localUniformDeviation; ring

/-- Absolute convergence of the literal sequence of conductor coefficients
over all natural moduli, with its zero term set to zero. -/
theorem smoothModulusConductor_absolute_summable (N : ℕ) {α : ℝ}
    (ha : 2/3<α) (ha1 : α≤1) (y : ℝ) :
    Summable (fun q : ℕ => ‖smoothModulusConductor q N α y‖) := by
  let F (q : ℕ) := ‖smoothModulusConductor q N α y‖
  let u (p : ℕ) := localUniformDeviation α p
  have hF (q : ℕ) : 0≤F q := norm_nonneg _
  have hzero : F 0 = 0 := by simp [F,smoothModulusConductor]
  have hone : F 1 = 1 := by simp [F,smoothModulusConductor_one]
  have hmul {q r : ℕ} (hc : q.Coprime r) : F (q*r) = F q * F r := by
    simp [F,smoothModulusConductor_mul hc]
  have hprime {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖F (p^j)‖) := by
    simp only [Real.norm_of_nonneg (hF _),F]
    apply (summable_nat_add_iff 1).1
    simpa only [smoothModulusConductor_prime_pow hp] using
      localConductorTail_abs_summable hp N (by linarith) ha1 y
  have hd := localUniformDeviation_summable ha
  apply summable_of_sum_range_le (c := exp (∑' p : LocalPrime, u p.val)) hF
  intro K
  have hK := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hone
    (@hmul) (@hprime) K
  have hsK : Summable (fun q : K.smoothNumbers => F q.val) := by
    simpa only [Real.norm_of_nonneg (hF _)] using hK.1
  calc
    _ = ∑ q ∈ (range K).erase 0, F q := by
      by_cases hm : 0∈range K
      · rw [← add_sum_erase _ _ hm,hzero,zero_add]
      · rw [erase_eq_of_notMem hm]
    _ ≤ ∑' q : K.smoothNumbers, F q.val :=
      sum_le_subtype_tsum _ _ F (fun q hq => Nat.mem_smoothNumbers_of_lt
        (Nat.pos_of_ne_zero (ne_of_mem_erase hq)) (mem_range.mp (mem_of_mem_erase hq))) hsK hF
    _ = ∏ p ∈ K.primesBelow, ∑' j : ℕ, F (p^j) := hK.2.tsum_eq
    _ ≤ ∏ p ∈ K.primesBelow, exp (u p) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact tsum_nonneg (fun j => hF (p^j))
      · intro p hp
        exact (norm_conductor_prime_sum_bound (Nat.prime_of_mem_primesBelow hp) N ha ha1 y).trans
          (by simpa only [add_comm] using Real.add_one_le_exp (u p))
    _ = exp (∑ p ∈ K.primesBelow, u p) := by rw [Real.exp_sum]
    _ ≤ _ := (Real.exp_le_exp).2 <| sum_le_subtype_tsum {p : ℕ | p.Prime} _ u
      (fun _ hp => Nat.prime_of_mem_primesBelow hp) hd (fun p => localUniformDeviation_nonneg ha (by positivity))

private theorem local_conductor_tsum_cast {p : ℕ} (hp : p.Prime) (N : ℕ)
    {α : ℝ} (ha : 2/3<α) (ha1 : α≤1) (y : ℝ) :
    (∑' j : ℕ, localConductorTerm p j N hp α y) =
      (localConductorLimit p N hp α y : ℂ) := by
  have hR := localSmoothDensity_tendsto_conductor_limit hp N (by linarith) ha1 y
  have hC := localSmoothDensity_tendsto_conductor_series hp N (by linarith) ha1 y
  exact tendsto_nhds_unique hC (Complex.continuous_ofReal.continuousAt.tendsto.comp hR)

/-- Literal infinite source identity, in complex form as a HasProd. -/
theorem smoothModulusConductor_euler_hasProd (N : ℕ) {α : ℝ}
    (ha : 2/3<α) (ha1 : α≤1) (y : ℝ) :
    HasProd (fun p : LocalPrime => (localConductorLimit p.val N p.property α y : ℂ))
      (∑' q : ℕ, smoothModulusConductor q N α y) := by
  have h := EulerProduct.eulerProduct_hasProd (f := fun q => smoothModulusConductor q N α y)
    (smoothModulusConductor_one N α y) (fun {_ _} hc => smoothModulusConductor_mul hc N α y)
    (smoothModulusConductor_absolute_summable N ha ha1 y) (by simp [smoothModulusConductor])
  change HasProd (fun p : Nat.Primes => (localConductorLimit p.val N p.property α y : ℂ)) _
  have he : (fun p : Nat.Primes => ∑' e : ℕ, smoothModulusConductor (p.val^e) N α y) =
      fun p : Nat.Primes => (localConductorLimit p.val N p.property α y : ℂ) := by
    funext p
    simp only [smoothModulusConductor_prime_pow p.property,local_conductor_tsum_cast p.property N ha ha1 y]
  rwa [he] at h

/-- The source singular series is exactly the product of the actual
limiting local factors, with no summability premise. -/
theorem smoothModulusConductor_euler_tprod (N : ℕ) {α : ℝ}
    (ha : 2/3<α) (ha1 : α≤1) (y : ℝ) :
    (∑' q : ℕ, smoothModulusConductor q N α y) =
      ∏' p : LocalPrime, (localConductorLimit p.val N p.property α y : ℂ) :=
  (smoothModulusConductor_euler_hasProd N ha ha1 y).tprod_eq.symm

end
end Patience.Sharp
