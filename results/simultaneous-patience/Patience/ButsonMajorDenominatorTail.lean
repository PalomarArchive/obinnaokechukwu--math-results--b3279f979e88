module
public import Patience.ButsonModulusSeries
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The source quantitative denominator tail

Drappeau–Shao, Appendix Lemma A.4 and Lemma 8.8 at k=1,s=3.
Multiply the actual prime-power bounds, absorb the fixed constant
per prime into an arbitrary positive power of q, then integrate. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

private theorem factored_modulus (q : ℕ) (hq : q≠0) :
    ∏ p ∈ q.primeFactors, p^(q.factorization p) = q := by
  simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq

private theorem factored_modulus_rpow (q : ℕ) (hq : q≠0) (t : ℝ) :
    (∏ p ∈ q.primeFactors, (p:ℝ)^((q.factorization p:ℝ)*t)) = (q:ℝ)^t := by
  have he : (∏ p ∈ q.primeFactors, (p:ℝ)^(q.factorization p)) = (q:ℝ) := by
    exact_mod_cast factored_modulus q hq
  rw [← he,← Real.finsetProd_rpow]
  · apply Finset.prod_congr rfl
    intro p _
    rw [← rpow_natCast (p:ℝ), ← rpow_mul (by positivity)]
  · intro p _
    positivity

/-- Actual all-modulus A.4 bound with the prime-power constant retained. -/
theorem smoothModulusConductor_norm_le_distinct_primes (N q : ℕ) (hq : q≠0)
    {α : ℝ} (ha : 0<α) (ha1 : α≤1) (y : ℝ) :
    ‖smoothModulusConductor q N α y‖ ≤
      (8:ℝ)^q.primeFactors.card * (q:ℝ)^(1-3*α) := by
  let F (n : ℕ) := ‖smoothModulusConductor n N α y‖
  have hF : F q = ∏ p ∈ q.primeFactors, F (p^(q.factorization p)) := by
    have hm (a b : ℕ) (h : a.Coprime b) : F (a*b) = F a * F b := by
      simp only [F,smoothModulusConductor_mul h,norm_mul]
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.multiplicative_factorization F hm (by simp [F,smoothModulusConductor_one]) hq
  calc
    F q = _ := hF
    _ ≤ ∏ p ∈ q.primeFactors, 8*(p:ℝ)^((q.factorization p:ℝ)*(1-3*α)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
      have hpp := Nat.prime_of_mem_primeFactors hp
      have he : q.factorization p≠0 := Finsupp.mem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hp)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [hm]
      dsimp [F]
      rw [smoothModulusConductor_prime_pow hpp, mul_comm ((m+1:ℕ):ℝ)]
      exact localConductorTerm_norm_le hpp m N ha ha1 y
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,factored_modulus_rpow q hq]

/-- The source constant-per-prime absorption, uniform in the modulus. -/
theorem eight_pow_primeFactors_le {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℕ, q≠0 →
      (8:ℝ)^q.primeFactors.card ≤ C * (q:ℝ)^ε := by
  have ht : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 8)
  let K : ℝ := (8:ℝ)^T
  refine ⟨K,by positivity,?_⟩
  intro q hq
  let s := q.primeFactors
  let g (p : ℕ) : ℝ := if p<T then 8 else 1
  have hg : (∏ p ∈ s, g p) ≤ K := by
    calc
      _ = ∏ p ∈ s.filter (·<T), (8:ℝ) := by rw [prod_filter]
      _ = (8:ℝ)^(s.filter (·<T)).card := Finset.prod_const _
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        have hsub : s.filter (·<T) ⊆ range T := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
        simpa only [card_range] using Finset.card_le_card hsub
  have hnon : 0≤(q:ℝ)^ε := rpow_nonneg (by positivity) _
  calc
    _ = ∏ p ∈ s, (8:ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, g p * (p:ℝ)^((q.factorization p:ℝ)*ε) := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
      have hb : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      have hm : (1:ℝ)≤q.factorization p := by
        exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by simpa only [Nat.support_factorization,s] using hp))
      have hr := rpow_le_rpow_of_exponent_le hb (show ε≤(q.factorization p:ℝ)*ε by nlinarith)
      by_cases hpT : p<T
      · simp only [g,ite_eq_left hpT]
        exact le_mul_of_one_le_right (by norm_num) ((one_le_rpow hb he.le).trans hr)
      · simp only [g,ite_eq_right hpT,one_mul]
        exact (hT p (Nat.le_of_not_gt hpT)).trans hr
    _ = (∏ p ∈ s, g p)*(q:ℝ)^ε := by
      rw [prod_mul_distrib]
      congr 1
      exact factored_modulus_rpow q hq ε
    _ ≤ K*(q:ℝ)^ε := mul_le_mul_of_nonneg_right hg hnon

/-- The source all-modulus bound, uniform in N, y, α. -/
theorem smoothModulusConductor_norm_le_rpow {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q N : ℕ), q≠0 → ∀ (α y : ℝ), 0<α → α≤1 →
      ‖smoothModulusConductor q N α y‖ ≤ C*(q:ℝ)^(1-3*α+ε) := by
  obtain ⟨C,hC,h⟩ := eight_pow_primeFactors_le he
  refine ⟨C,hC,fun q N hq α y ha ha1 => ?_⟩
  have hq0 : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
  calc
    _ ≤ (8:ℝ)^q.primeFactors.card*(q:ℝ)^(1-3*α) :=
      smoothModulusConductor_norm_le_distinct_primes N q hq ha ha1 y
    _ ≤ (C*(q:ℝ)^ε)*(q:ℝ)^(1-3*α) :=
      mul_le_mul_of_nonneg_right (h q hq) (rpow_nonneg hq0.le _)
    _ = _ := by rw [mul_assoc,← rpow_add hq0,add_comm ε]

/-- Quantitative absolute tail of the actual source singular series
for every positive integer cutoff. -/
theorem smoothModulusConductor_tail_norm_le {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Q N : ℕ), 0<Q → ∀ (α y : ℝ), 2+ε<3*α → α≤1 →
      (∑' j : ℕ, ‖smoothModulusConductor (j+Q+1) N α y‖) ≤
        C*(Q:ℝ)^(2-3*α+ε)/(3*α-2-ε) := by
  obtain ⟨C,hC,h⟩ := smoothModulusConductor_norm_le_rpow he
  refine ⟨C,hC,fun Q N hQ α y ha ha1 => ?_⟩
  let t := 1-3*α+ε
  have ht : t < -1 := by dsimp [t]; linarith
  have hQ0 : (0:ℝ)<Q := by exact_mod_cast hQ
  let f (v : ℝ) := v^t
  have hi : IntegrableOn f (Ioi (Q:ℝ)) := integrableOn_Ioi_rpow_of_lt ht hQ0
  have hf : AntitoneOn f (Ici (Q:ℝ)) := by
    intro x hx z _ hxz
    exact rpow_le_rpow_of_nonpos (hQ0.trans_le hx) hxz (by linarith)
  have hs : Summable (fun j : ℕ => ((j+Q+1:ℕ):ℝ)^t) :=
    (summable_nat_rpow.mpr ht).comp_injective (fun _ _ hz => by omega)
  have hn := (smoothModulusConductor_absolute_summable N (by linarith) ha1 y).comp_injective
    (i := fun j : ℕ => j+Q+1) (fun a b hz => by
      change a+Q+1=b+Q+1 at hz
      omega)
  calc
    _ ≤ ∑' j : ℕ, C*((j+Q+1:ℕ):ℝ)^t :=
      hn.tsum_le_tsum (fun j => h _ N (by omega) α y (by linarith) ha1) (hs.mul_left C)
    _ = C * ∑' j : ℕ, f (j+Q+1:ℕ) := hs.tsum_mul_left C
    _ ≤ C * ∫ v in Ioi (Q:ℝ), f v :=
      mul_le_mul_of_nonneg_left (hf.tsum_comp_add_le_integral Q hi (fun v hv =>
        rpow_nonneg (hQ0.trans hv).le _)) hC.le
    _ = _ := by
      unfold f
      rw [integral_Ioi_rpow_of_lt ht hQ0]
      have hdt : t+1 = -(3*α-2-ε) := by dsimp [t]; ring
      rw [hdt,div_neg,← neg_div,neg_neg]
      have he' : -(3*α-2-ε)=2-3*α+ε := by ring
      rw [he']
      ring
/-- Quantitative Lemma 8.8 for real Q≥2 in the source range,
with the actual Euler product and the exact finite truncation q≤Q. -/
theorem smoothModulusConductor_truncated_euler {a ε : ℝ}
    (he : 0<ε) (ha : 2+ε<3*a) :
    ∃ C : ℝ, 0<C ∧ ∀ (Q : ℝ), 2≤Q → ∀ (N : ℕ) (α y : ℝ), a≤α → α≤1 →
      ‖(∑ q ∈ range (⌊Q⌋₊+1), smoothModulusConductor q N α y) -
        ∏' p : LocalPrime, (localConductorLimit p.val N p.property α y : ℂ)‖ ≤
        C*Q^(2-3*α+ε) := by
  obtain ⟨C,hC,h⟩ := smoothModulusConductor_tail_norm_le he
  let d := 3*a-2-ε
  have hd : 0<d := by dsimp [d]; linarith
  refine ⟨2*C/d,by positivity,fun Q hQ N α y haα ha1 => ?_⟩
  let L := ⌊Q⌋₊
  have hQ0 : 0<Q := by linarith
  have hL : 0<L := by
    have hL1 : 1≤L := (Nat.le_floor_iff hQ0.le).2 (by norm_num; linarith)
    omega
  have hQa : Q/2 ≤ (L:ℝ) := by
    have hh := Nat.lt_floor_add_one Q
    change Q < (L:ℝ)+1 at hh
    linarith
  have ha' : 2+ε<3*α := by linarith
  have ha0 : 2/3<α := by linarith
  let s := 2-3*α+ε
  have hs0 : s<0 := by dsimp [s]; linarith
  have hs1 : -1<s := by dsimp [s]; linarith
  have hscale : (L:ℝ)^s≤2*Q^s := by
    calc
      _ ≤ (Q/2)^s := rpow_le_rpow_of_nonpos (by positivity) hQa hs0.le
      _ = (2:ℝ)^(-s)*Q^s := by
        rw [div_rpow hQ0.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num)]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hQ0.le _)
        simpa only [rpow_one] using
          (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show -s≤1 by linarith))
  let F (q : ℕ) := smoothModulusConductor q N α y
  have hnorm : Summable (fun q => ‖F q‖) :=
    smoothModulusConductor_absolute_summable N ha0 ha1 y
  have htail : Summable (fun j : ℕ => ‖F (j+L+1)‖) := hnorm.comp_injective
    (i := fun j : ℕ => j+L+1) (fun a b hab => by change a+L+1=b+L+1 at hab; omega)
  rw [← smoothModulusConductor_euler_tprod N ha0 ha1 y]
  change ‖(∑ q ∈ range (L+1), F q) - ∑' q : ℕ, F q‖ ≤ _
  rw [← hnorm.of_norm.sum_add_tsum_nat_add (L+1),sub_add_cancel_left,norm_neg]
  simp_rw [← Nat.add_assoc]
  calc
    _ ≤ ∑' j : ℕ, ‖F (j+L+1)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ C*(L:ℝ)^s/(3*α-2-ε) := h L N hL α y ha' ha1
    _ ≤ C*(2*Q^s)/d := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hscale hC.le) hd (by dsimp [d]; linarith)
    _ = _ := by ring


end
end Patience.Sharp
