module
public import Patience.ButsonMajorPrincipalRamanujan

/-! # The actual primitive principal sum and its coefficient model -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The signed primitive divisor operator (actual principal Gauss
normalization), as an operator on the slow wave at each divisor. -/
def smoothMajorPrincipalPrimitiveSum (q : ℕ) (y : ℝ) (f : ℕ→ℂ) : ℂ :=
  ∑ d ∈ q.divisors.filter (smoothDivisorAdmissible y),
    let m := q/d
    ((ArithmeticFunction.moebius m:ℂ)/(m.totient:ℂ))*
      ∑ e ∈ m.divisors.filter (smoothDivisorAdmissible y),
        (ArithmeticFunction.moebius e:ℂ)*f (d*e)

/-- The actual principal term is this genuine operator on the
actual cutoff- and phase-scaled slow waves for each divisor. -/
theorem smoothMajorSourcePrincipal_eq_primitiveSum (x y δ : ℝ) (q a : ℕ) (ha : a.Coprime q) :
    smoothMajorSourcePrincipal x y δ q a =
      smoothMajorPrincipalPrimitiveSum q y (fun n =>
        smoothCircleWave ⌊x/(n:ℝ)⌋₊ y ((n:ℝ)*δ)) := by
  unfold smoothMajorSourcePrincipal smoothMajorPrincipalPrimitiveSum
  apply Finset.sum_congr rfl
  intro d hd
  let m := q/d
  have hd' := (Finset.mem_filter.mp hd).1
  have hm : 0<m := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd')) (Nat.dvd_of_mem_divisors hd'))
    (Nat.pos_of_mem_divisors hd')
  let _ : NeZero m := ⟨hm.ne'⟩
  dsimp only
  rw [dite_eq_right hm.ne']
  have hu : IsUnit (a:ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr
    (ha.of_dvd_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd')))
  rw [smoothDirichletGauss_principal_primitive m a hu]

private theorem principal_admissible_mul {d e : ℕ} (y : ℝ) :
    smoothDivisorAdmissible y (d*e) ↔
      smoothDivisorAdmissible y d ∧ smoothDivisorAdmissible y e := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
      fun p hp he => h p hp (dvd_mul_of_dvd_right he _)⟩
  · rintro ⟨hd,he⟩ p hp hde
    exact (hp.dvd_mul.mp hde).elim (hd p hp) (he p hp)

private theorem principal_divisorMass {n : ℕ} (hn : n≠0) (α y : ℝ) :
    smoothMajorDivisorMass α y n =
      if smoothDivisorAdmissible y n then (n:ℝ)^(-α) else 0 := by
  unfold smoothMajorDivisorMass
  by_cases h : smoothDivisorAdmissible y n
  · have HH : n≠0 ∧ ∀ p ∈ n.primeFactors, (p:ℝ)≤y := ⟨hn, fun p hp =>
      h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩
    rw [ite_eq_left HH,ite_eq_left h]
  · have HH : ¬(n≠0 ∧ ∀ p ∈ n.primeFactors, (p:ℝ)≤y) :=
      fun hh => h (fun p hp hpn => hh.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩))
    rw [ite_eq_right HH,ite_eq_right h]

/-- Applying the primitive principal operator to the literal
divisor powers and common constant recovers the exact published
arithmetic coefficient, not an extra arithmetic assumption. -/
theorem smoothMajorPrimitiveSum_model (q a : ℕ) [NeZero q] (α y : ℝ) (K : ℂ) (ha : a.Coprime q) :
    smoothMajorPrincipalPrimitiveSum q y (fun n => (((n:ℝ)^(-α):ℝ):ℂ)*K) =
      smoothModulusWave q α y (a:ZMod q)*K := by
  rw [← smoothMajorSourceCoefficient_eq_wave]
  unfold smoothMajorPrincipalPrimitiveSum smoothMajorSourceCoefficient
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  let m := q/d
  have hdq := Nat.dvd_of_mem_divisors hd
  have hq := NeZero.ne q
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hm : 0<m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdq) hd₀
  let _ : NeZero (q/d) := ⟨hm.ne'⟩
  have hu : IsUnit (a:ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr
    (ha.of_dvd_right (Nat.div_dvd_of_dvd hdq))
  simp_rw [smoothMajorCompleteGcdFiber_gauss q d a hd]
  by_cases hdS : smoothDivisorAdmissible y d
  · rw [ite_eq_left hdS,Finset.sum_filter]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have he₀ : e≠0 := (Nat.pos_of_mem_divisors he).ne'
    rw [principal_divisorMass (mul_ne_zero hd₀.ne' he₀)]
    change _ = (_*smoothDirichletGauss m (a:ZMod m) 1)*K
    by_cases heS : smoothDivisorAdmissible y e
    · have hdeS := (principal_admissible_mul y).mpr ⟨hdS,heS⟩
      rw [ite_eq_left heS,ite_eq_left hdeS,Complex.ofReal_mul,Complex.ofReal_mul,
        Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_intCast]
      have heq := smoothDirichletGauss_principal_primitive m a hu
      change ((ArithmeticFunction.moebius m:ℂ)/(m.totient:ℂ))*
        ((ArithmeticFunction.moebius e:ℂ)*(((((d*e:ℕ):ℝ)^(-α):ℝ):ℂ)*K)) =
          ((m.totient:ℂ)⁻¹*((ArithmeticFunction.moebius e:ℂ)*
            ((((d*e:ℕ):ℝ)^(-α):ℝ):ℂ)))*smoothDirichletGauss m (a:ZMod m) 1*K
      linear_combination ((ArithmeticFunction.moebius e:ℂ)*((((d*e:ℕ):ℝ)^(-α):ℝ):ℂ)*K)*heq.symm
    · have hdeS : ¬smoothDivisorAdmissible y (d*e) :=
        fun h => heS ((principal_admissible_mul y).mp h).2
      simp [heS,hdeS]
  · rw [ite_eq_right hdS]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have hdeS : ¬smoothDivisorAdmissible y (d*e) :=
      fun h => hdS ((principal_admissible_mul y).mp h).1
    rw [principal_divisorMass (mul_ne_zero hd₀.ne' (Nat.pos_of_mem_divisors he).ne')]
    simp [hdeS]

end
end Patience.Sharp
