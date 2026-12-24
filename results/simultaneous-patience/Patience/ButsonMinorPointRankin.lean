module
public import Patience.ButsonMinorPointFactorSum
public import Patience.ButsonAnalyticSaddle
public import Mathlib.NumberTheory.EulerProduct.Basic

/-! # The actual finite-prime real zeta and Rankin bound

This is the finite Euler product underlying the published
friable-count estimates (Hildebrand–Tenenbaum, Trans. AMS 296
(1986), (1.4), the unnumbered ζ(s,y) definition in §2, and (2.1)).
It yields the unconditional
Rankin bound but does not assert the saddle-point approximation
or the uniform ratio for scaled counts. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The truncated Euler product ζ(s,y), for positive real s. -/
def friableRealZeta (y s : ℝ) : ℝ :=
  ∏ p ∈ saddlePrimes y, (1-(p:ℝ)^(-s))⁻¹

/-- The exact source Ψ with real x and inclusive integer endpoints. -/
def friableCountReal (x y : ℝ) : ℝ := (friables ⌊x⌋₊ y).card

theorem friableRealZeta_pos (y : ℝ) {s : ℝ} (hs : 0<s) :
    0<friableRealZeta y s := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
  exact inv_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)))

private theorem rpow_prime_power (p n : ℕ) (s : ℝ) :
    ((p^n:ℕ):ℝ)^(-s) = ((p:ℝ)^(-s))^n := by
  rw [Nat.cast_pow,← rpow_natCast (p:ℝ) n,← rpow_mul (by positivity : (0:ℝ)≤p),
    mul_comm (n:ℝ) (-s),rpow_mul (by positivity : (0:ℝ)≤p),rpow_natCast]

/-- Actual Dirichlet-series identity over all positive integers whose
prime factors are ≤y. It applies for s>0, not just the full zeta s>1. -/
theorem hasSum_friableRealZeta (y : ℝ) {s : ℝ} (hs : 0<s) :
    HasSum (fun n : Nat.factoredNumbers (saddlePrimes y) => (n.val:ℝ)^(-s))
      (friableRealZeta y s) := by
  let f (n : ℕ) : ℝ := (n:ℝ)^(-s)
  have hf₁ : f 1=1 := by simp [f]
  have hmul {m n : ℕ} (_h : m.Coprime n) : f (m*n)=f m*f n := by
    simp [f, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg (α:=ℝ) m)
      (Nat.cast_nonneg (α:=ℝ) n)]
  have hsumm {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    have hq : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hlt := rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
    have hnonneg : 0≤(p:ℝ)^(-s) := by positivity
    simpa only [f,rpow_prime_power,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hnonneg _)] using
      (summable_geometric_of_lt_one hnonneg hlt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf₁ @hmul @hsumm (saddlePrimes y)).2
  have hfilter : (saddlePrimes y).filter Nat.Prime = saddlePrimes y :=
    Finset.filter_true_of_mem (fun p hp => (mem_saddlePrimes.mp hp).1)
  rw [hfilter] at h
  have hprod :
      (∏ p ∈ saddlePrimes y, ∑' n : ℕ, f (p^n)) = friableRealZeta y s := by
    unfold friableRealZeta
    apply Finset.prod_congr rfl
    intro p hp
    have hq : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
    simp only [f,rpow_prime_power]
    exact tsum_geometric_of_lt_one (by positivity) (rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs))
  exact hprod ▸ h

private theorem friable_mem_factored {N n : ℕ} {y : ℝ} (h : n∈friables N y) :
    n∈Nat.factoredNumbers (saddlePrimes y) := by
  rw [Nat.mem_factoredNumbers]
  obtain ⟨_,hn,hp⟩ := mem_friables_iff.mp h
  exact ⟨hn.ne',fun p hq => mem_saddlePrimes.mpr
    ⟨Nat.prime_of_mem_primeFactorsList hq,
      hp p (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩⟩

/-- The classical Rankin upper bound for the actual finite count and
actual finite Euler product, including real cutoff x and y. -/
theorem friableCountReal_le_rankin {x y s : ℝ} (hx : 0<x) (hs : 0<s) :
    friableCountReal x y ≤ x^s * friableRealZeta y s := by
  classical
  let S := friables ⌊x⌋₊ y
  let e : {n // n∈S} ↪ Nat.factoredNumbers (saddlePrimes y) :=
    ⟨fun n => ⟨n.val,friable_mem_factored n.property⟩,fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers (saddlePrimes y) => x.val) h)⟩
  let f (n : Nat.factoredNumbers (saddlePrimes y)) : ℝ := (n.val:ℝ)^(-s)
  have hF : (∑ n ∈ S, (n:ℝ)^(-s)) ≤ friableRealZeta y s := by
    rw [← (hasSum_friableRealZeta y hs).tsum_eq]
    have h := (hasSum_friableRealZeta y hs).summable.sum_le_tsum (S.attach.map e)
      (fun n _ => rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n.val) (-s))
    change (∑ n ∈ S.attach.map e, f n) ≤ ∑' n, f n at h
    rw [Finset.sum_map] at h
    let g (n : ℕ) := (n:ℝ)^(-s)
    change (∑ n ∈ S.attach, g n.val) ≤ ∑' n, f n at h
    rw [Finset.sum_attach S g] at h
    exact h
  calc
    friableCountReal x y = ∑ _n ∈ S, (1:ℝ) := by simp [S,friableCountReal]
    _ ≤ ∑ n ∈ S, x^s * (n:ℝ)^(-s) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnX,hn0,_⟩ := mem_friables_iff.mp hn
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
      have hnx : (n:ℝ)≤x := (Nat.le_floor_iff' hn0.ne').mp hnX
      rw [rpow_neg hn'.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (rpow_pos_of_pos hn' _)).2 (by
        rw [one_mul]; exact rpow_le_rpow hn'.le hnx hs.le)
    _ = x^s*(∑ n ∈ S, (n:ℝ)^(-s)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (rpow_nonneg hx.le _)

end
end Patience.Sharp
