module
public import Patience.ButsonModulusWeight
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors

/-! # Lemma A.1: the source Möbius expression on a prime power

The weight at b has an actual gcd stratum exponent v. In the divisor
sum only 1 and p can have nonzero Möbius value; both cutoff branches
and the modulus-one stratum are retained. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The friable factor d^(-α) with the literal cutoff on prime factors. -/
def smoothMajorDivisorMass (α y : ℝ) (d : ℕ) : ℝ :=
  if d≠0 ∧ ∀ p ∈ d.primeFactors, (p:ℝ)≤y then (d:ℝ)^(-α) else 0

theorem smoothMajorDivisorMass_prime_pow {p : ℕ} (hp : p.Prime) (v : ℕ) (α y : ℝ) :
    smoothMajorDivisorMass α y (p^v) =
      if v=0 ∨ (p:ℝ)≤y then (p:ℝ)^(-α*(v:ℝ)) else 0 := by
  by_cases hv : v=0
  · subst v
    simp [smoothMajorDivisorMass]
  · have hr : ((p:ℝ)^v)^(-α) = (p:ℝ)^(-α*(v:ℝ)) := by
      rw [← Real.rpow_natCast (p:ℝ), ← Real.rpow_mul (by positivity),mul_comm]
    simp [smoothMajorDivisorMass,Nat.primeFactors_prime_pow hv hp,hv,hp.ne_zero,hr]

/-- The coefficient of a residue in the actual source divisor expansion,
written with the gcd divisor supplied as d. -/
def smoothMajorMoebiusWeight (q d : ℕ) (α y : ℝ) : ℝ :=
  (Nat.totient (q/d):ℝ)⁻¹ *
    ∑ e ∈ (q/d).divisors, (ArithmeticFunction.moebius e:ℝ) * smoothMajorDivisorMass α y (d*e)

private theorem smoothMajorPrime_divisorSum {p : ℕ} (hp : p.Prime) (v j : ℕ) (α y : ℝ) :
    (∑ e ∈ (p^j).divisors, (ArithmeticFunction.moebius e:ℝ) * smoothMajorDivisorMass α y (p^v*e)) =
      smoothMajorDivisorMass α y (p^v) -
        if j=0 then 0 else smoothMajorDivisorMass α y (p^(v+1)) := by
  rw [Nat.divisors_prime_pow hp,Finset.sum_map]
  change (∑ k ∈ range (j+1), (ArithmeticFunction.moebius (p^k):ℝ)*smoothMajorDivisorMass α y (p^v*p^k)) = _
  cases j with
  | zero => simp
  | succ j =>
    rw [sum_range_succ',sum_range_succ']
    have hz (k : ℕ) : ArithmeticFunction.moebius (p^(k+1+1)) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp
    simp_rw [hz]
    simp only [Int.cast_zero,zero_mul,sum_const_zero,zero_add,pow_succ,
      pow_zero,mul_one,ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,
      neg_mul,one_mul,Nat.succ_ne_zero,ite_false,sub_eq_add_neg]
    ring

private theorem major_totient_shift {p : ℕ} (hp : p.Prime) (v j : ℕ) (hj : 0<j) :
    Nat.totient (p^(v+j)) = p^v*Nat.totient (p^j) := by
  rw [Nat.totient_prime_pow hp (by omega : 0<v+j),Nat.totient_prime_pow hp hj,
    show v+j-1=v+(j-1) by omega,pow_add,mul_assoc]

/-- The Appendix A.1 pointwise identity at an actual prime-power residue. -/
theorem smoothMajorMoebiusWeight_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ)
    (α y : ℝ) (b : ZMod (p^m)) :
    smoothMajorMoebiusWeight (p^m) (Nat.gcd b.val (p^m)) α y =
      localSmoothWeight p m α y b := by
  let v := localExponent p m b
  obtain ⟨hv,hg⟩ := localExponent_spec hp b
  change v≤m at hv
  change Nat.gcd b.val (p^m)=p^v at hg
  let j := m-v
  have hm : m=v+j := by dsimp [j]; omega
  have hquot : p^m / p^v = p^j := by
    rw [hm,pow_add,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  simp only [smoothMajorMoebiusWeight,hg,hquot,smoothMajorPrime_divisorSum hp]
  change _ = (if y<(p:ℝ) then
    if v=0 then (Nat.totient (p^m):ℝ)⁻¹ else 0
    else if v<m then
      (Nat.totient (p^m):ℝ)⁻¹ * (p:ℝ)^((1-α)*(v:ℝ)) * (1-(p:ℝ)^(-α))
      else (p:ℝ)^(-α*(m:ℝ)))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  by_cases hj : j=0
  · have hvM : v=m := by omega
    simp only [hj,pow_zero,Nat.totient_one,Nat.cast_one,inv_one,ite_true,sub_zero,one_mul,
      smoothMajorDivisorMass_prime_pow hp,hvM,lt_self_iff_false,ite_false]
    by_cases hy : y<(p:ℝ)
    · by_cases hk : m=0 <;> simp [hy,not_le.mpr hy,hk]
    · simp [hy,le_of_not_gt hy]
  · have hjp := Nat.pos_of_ne_zero hj
    have hvm : v<m := by omega
    by_cases hy : y<(p:ℝ)
    · by_cases hv0 : v=0
      · have hjm : j=m := by omega
        have hm0 : m≠0 := by omega
        simp [smoothMajorDivisorMass,hy,not_le.mpr hy,hv0,hjm,hm0,hp.primeFactors,hp.ne_zero]
      · simp [smoothMajorDivisorMass_prime_pow hp,hy,not_le.mpr hy,hv0,hj]
    · have hy' := le_of_not_gt hy
      simp only [smoothMajorDivisorMass_prime_pow hp,hy',or_true,ite_true,
        hj,ite_false,hy, hvm]
      have ht : (Nat.totient (p^m):ℝ) = (p:ℝ)^v*(Nat.totient (p^j):ℝ) := by
        have HH : Nat.totient (p^m) = p^v*Nat.totient (p^j) := hm ▸ major_totient_shift hp v j hjp
        exact_mod_cast HH
      have hd : (Nat.totient (p^j):ℝ)≠0 := by
        exact_mod_cast (Nat.totient_pos.2 (pow_pos hp.pos j)).ne'
      rw [ht,show -α*((v+1:ℕ):ℝ)=(-α*(v:ℝ))+(-α) by push_cast; ring,
        rpow_add hp0,show (1-α)*(v:ℝ) = (v:ℝ)+(-α*(v:ℝ)) by ring,
        rpow_add hp0,rpow_natCast]
      field_simp [pow_ne_zero v hp0.ne',hd]

end
end Patience.Sharp
