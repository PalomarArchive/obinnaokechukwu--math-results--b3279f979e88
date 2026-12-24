module
public import Patience.ButsonMajorHarperNormalMangoldt
public import Patience.ButsonMinorPointCharacterRealGap
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Omitted Euler primes in the ordinary Mangoldt prefix

Changing the level of a primitive character affects only powers of
primes dividing the larger modulus. The actual omitted Mangoldt
weight is bounded without any analytic or density premise. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

private theorem harper_prime_log_sum_le {m : ℕ} (hm : 0<m) :
    ∑ p∈m.primeFactors, Real.log (p:ℝ)≤Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).ne_zero),← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- The exact difference, summing true `Λ(n)χ(n)n^{-iτ}` up to the
inclusive real cutoff, is bounded by the total omitted prime weight. -/
theorem smoothHarper_imprimitive_prefix_difference {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (τ : ℝ) {x : ℝ} (hx : 1≤x) :
    ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-
      smoothCharacterMangoldtMoment x χ.primitiveCharacter ((τ:ℂ)*I)‖≤
      Real.log m*Real.log x/Real.log 2 := by
  let F (n : ℕ) : ℂ := (vonMangoldt n:ℂ)*(χ (n:ZMod m)-
      χ.primitiveCharacter (n:ZMod χ.conductor))*smoothPerronGeo n ((τ:ℂ)*I)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hF (n : ℕ) (hn : ¬IsPrimePow n) : F n=0 := by
    simp [F,show vonMangoldt n=0 from vonMangoldt_eq_zero_iff.mpr hn]
  have he : smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-
      smoothCharacterMangoldtMoment x χ.primitiveCharacter ((τ:ℂ)*I) =
      ∑ n∈Ioc 0 ⌊x⌋₊ with IsPrimePow n,F n := by
    unfold smoothCharacterMangoldtMoment
    rw [← sum_sub_distrib, sum_filter_of_ne]
    · apply sum_congr rfl
      intro n _
      unfold F
      ring
    · intro n _ hn
      by_contra hp
      exact hn (hF n hp)
  rw [he,Chebyshev.sum_PrimePow_eq_sum_sum F (by linarith)]
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogm : 0≤Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlogx : 0≤Real.log x := Real.log_nonneg hx
  have hP (k p : ℕ) (hk : 0<k) (hp : p.Prime) :
      ‖F (p^k)‖≤ (if p∈m.primeFactors then Real.log (p:ℝ) else 0) := by
    have hZ : ‖smoothPerronGeo (p^k) ((τ:ℂ)*I)‖=1 := by
      unfold smoothPerronGeo
      rw [Complex.norm_exp]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,neg_zero,Real.exp_zero]
    have hΛ : vonMangoldt (p^k)=Real.log (p:ℝ) := by
      rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    have hp₁ : (1:ℝ)≤p := by exact_mod_cast hp.one_le
    have hL : 0≤Real.log (p:ℝ) := Real.log_nonneg hp₁
    have hN : ‖χ ((p^k:ℕ):ZMod m) - χ.primitiveCharacter ((p^k:ℕ):ZMod χ.conductor)‖≤
        (if p∈m.primeFactors then 1 else 0) := by
      by_cases hd : p∣m
      · -- The shared prime forces noncoprimality.
        have hnC : ¬Nat.Coprime (p^k) m := by
          intro hnC
          exact hp.not_dvd_one (hnC.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p hk.ne') hd)
        have hNU : ¬IsUnit ((p^k:ℕ):ZMod m) := fun hU =>
          hnC ((ZMod.isUnit_iff_coprime _ _).mp hU)
        rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩),χ.map_nonunit hNU,zero_sub,norm_neg]
        exact χ.primitiveCharacter.norm_le_one _
      · have hC : Nat.Coprime (p^k) m := (hp.coprime_iff_not_dvd.mpr hd).pow_left _
        have hEq := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ:=χ.primitiveCharacter)
          χ.conductor_dvd_level (by exact_mod_cast hC : IsCoprime ((p^k:ℕ):ℤ) (m:ℤ))
        rw [χ.changeLevel_primitiveCharacter] at hEq
        simp only [Int.cast_natCast] at hEq
        rw [hEq,sub_self,norm_zero,ite_eq_right]
        exact fun hm' => hd ((Nat.mem_primeFactors.mp hm').2.1)
    unfold F
    rw [norm_mul,norm_mul,hZ,mul_one,hΛ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
    by_cases hpM : p∈m.primeFactors
    · rw [ite_eq_left hpM] at hN ⊢
      simpa using mul_le_mul_of_nonneg_left hN hL
    · rw [ite_eq_right hpM] at hN ⊢
      simpa using mul_le_mul_of_nonneg_left hN hL
  have hTerm (k : ℕ) (hk : k∈Icc 1 ⌊Real.log x/Real.log 2⌋₊) :
      ∑ p∈Ioc 0 ⌊x^((1:ℝ)/k)⌋₊ with p.Prime, ‖F (p^k)‖≤Real.log m := by
    let P := (Ioc 0 ⌊x^((1:ℝ)/k)⌋₊).filter Nat.Prime
    change ∑ p∈P, ‖F (p^k)‖≤Real.log m
    have hK : 0<k := (mem_Icc.mp hk).1
    calc
      _ ≤ ∑ p∈P, if p∈m.primeFactors then Real.log (p:ℝ) else 0 :=
        sum_le_sum fun p hp => hP k p hK (mem_filter.mp hp).2
      _ = ∑ p∈P.filter (fun p => p∈m.primeFactors), Real.log (p:ℝ) := (sum_filter _ _).symm
      _ ≤ ∑ p∈m.primeFactors, Real.log (p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      _ ≤ _ := harper_prime_log_sum_le hm
  calc
    _ ≤ ∑ k∈Icc 1 ⌊Real.log x/Real.log 2⌋₊,
        ∑ p∈Ioc 0 ⌊x^((1:ℝ)/k)⌋₊ with p.Prime, ‖F (p^k)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k∈Icc 1 ⌊Real.log x/Real.log 2⌋₊, Real.log (m:ℝ) := sum_le_sum hTerm
    _ = (⌊Real.log x/Real.log 2⌋₊:ℝ)*Real.log m := by simp [Nat.card_Icc]
    _ ≤ _ := by
      rw [mul_div_assoc,mul_comm (Real.log (m:ℝ))]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hlogx h2.le)) hlogm

end
end Patience.Sharp
