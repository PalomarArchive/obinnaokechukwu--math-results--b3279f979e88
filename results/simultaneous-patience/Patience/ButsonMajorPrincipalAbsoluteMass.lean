module
public import Patience.ButsonMajorPrincipalRamanujan
public import Patience.ButsonMajorWaveEnvelope
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-! # Absolute mass of the literal degree-one principal divisor terms -/

@[expose] public section
namespace Patience.Sharp
open Finset Real ArithmeticFunction
open scoped zeta
noncomputable section

private def principalAbsSmall (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => |(ArithmeticFunction.moebius e:ℝ)| *(e:ℝ)^(-a),by simp⟩

private theorem principalAbsSmall_mult (a : ℝ) : (principalAbsSmall a).IsMultiplicative := by
  constructor
  · simp [principalAbsSmall]
  · intro m n hm
    change |(ArithmeticFunction.moebius (m*n):ℝ)| *((m*n:ℕ):ℝ)^(-a)=_
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm,Int.cast_mul,abs_mul,
      Nat.cast_mul,Real.mul_rpow m.cast_nonneg n.cast_nonneg]
    change _ = (|(ArithmeticFunction.moebius m:ℝ)| *(m:ℝ)^(-a))*
      (|(ArithmeticFunction.moebius n:ℝ)| *(n:ℝ)^(-a))
    ring

private def principalAbsInner (a : ℝ) : ArithmeticFunction ℝ :=
  principalAbsSmall a * (ζ:ArithmeticFunction ℝ)

private theorem principalAbsInner_mult (a : ℝ) : (principalAbsInner a).IsMultiplicative :=
  (principalAbsSmall_mult a).mul (ArithmeticFunction.isMultiplicative_zeta.natCast)

private theorem principalAbsInner_eq (a : ℝ) (m : ℕ) :
    principalAbsInner a m=∑ e ∈ m.divisors, |(ArithmeticFunction.moebius e:ℝ)| *(e:ℝ)^(-a) := by
  unfold principalAbsInner
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  rfl

private def principalAbsStratum (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => |(ArithmeticFunction.moebius m:ℝ)| *(m:ℝ)^a/(m.totient:ℝ)*principalAbsInner a m,
    by simp⟩

private theorem principalAbsStratum_mult (a : ℝ) : (principalAbsStratum a).IsMultiplicative := by
  constructor
  · have ha := (principalAbsInner_mult a).map_one
    simp [principalAbsStratum,ha]
  · intro m n hc
    change |(ArithmeticFunction.moebius (m*n):ℝ)| *((m*n:ℕ):ℝ)^a/((m*n).totient:ℝ)*
      principalAbsInner a (m*n)=_
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,abs_mul,
      Nat.cast_mul,Real.mul_rpow m.cast_nonneg n.cast_nonneg,Nat.totient_mul hc,Nat.cast_mul,
      (principalAbsInner_mult a).map_mul_of_coprime hc]
    change _ = (|(ArithmeticFunction.moebius m:ℝ)| *(m:ℝ)^a/(m.totient:ℝ)*principalAbsInner a m)*
      (|(ArithmeticFunction.moebius n:ℝ)| *(n:ℝ)^a/(n.totient:ℝ)*principalAbsInner a n)
    ring

private def principalAbsTotal (a : ℝ) : ArithmeticFunction ℝ :=
  principalAbsStratum a * (ζ:ArithmeticFunction ℝ)

private theorem principalAbsTotal_mult (a : ℝ) : (principalAbsTotal a).IsMultiplicative :=
  (principalAbsStratum_mult a).mul (ArithmeticFunction.isMultiplicative_zeta.natCast)

private theorem principalAbsTotal_eq (a : ℝ) (m : ℕ) :
    principalAbsTotal a m=∑ e ∈ m.divisors, principalAbsStratum a e := by
  exact ArithmeticFunction.coe_mul_zeta_apply

private theorem principalAbsStratum_prime (a : ℝ) {p : ℕ} (hp : p.Prime) :
    principalAbsStratum a p = ((p:ℝ)^a+1)/((p:ℝ)-1) := by
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  change |(ArithmeticFunction.moebius p:ℝ)| *(p:ℝ)^a/(p.totient:ℝ)*principalAbsInner a p=_
  rw [principalAbsInner_eq,hp.divisors,Finset.sum_pair (Ne.symm hp.ne_one),
    ArithmeticFunction.moebius_apply_one,ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le]
  simp only [Int.cast_one,Int.cast_neg,abs_one,one_rpow,one_mul,abs_neg,Nat.cast_one]
  rw [rpow_neg hp₀.le]
  have hpA : (p:ℝ)^a≠0 := (rpow_pos_of_pos hp₀ _).ne'
  field_simp

private theorem principalAbsTotal_prime_pow {a : ℝ} (ha : a≤1) {p : ℕ} (hp : p.Prime)
    (m : ℕ) (hm : 0<m) : principalAbsTotal a (p^m)≤4 := by
  rw [principalAbsTotal_eq,Nat.divisors_prime_pow hp,Finset.sum_map]
  change (∑ k ∈ range (m+1), principalAbsStratum a (p^k))≤4
  have hZero (k : ℕ) (hk : 2≤k) : principalAbsStratum a (p^k)=0 := by
    change |(ArithmeticFunction.moebius (p^k):ℝ)| *((p^k:ℕ):ℝ)^a/
      ((p^k).totient:ℝ)*principalAbsInner a (p^k)=0
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [show k≠1 by omega]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [sum_range_succ',sum_range_succ']
  simp only [pow_zero,(principalAbsStratum_mult a).map_one]
  have hz : (∑ k ∈ range m, principalAbsStratum a (p^(k+1+1)))=0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact hZero k.succ.succ (by omega)
  rw [hz,zero_add,zero_add,pow_one,principalAbsStratum_prime a hp]
  have hp₁ : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have h := rpow_le_rpow_of_exponent_le hp₁.le ha
  rw [rpow_one] at h
  have h3 : ((p:ℝ)^a+1)/((p:ℝ)-1)≤3 := by
    apply (div_le_iff₀ (sub_pos.mpr hp₁)).mpr
    linarith only [h,hp₂]
  linarith

private theorem principalAbsTotal_nonneg (a : ℝ) (m : ℕ) : 0≤principalAbsTotal a m := by
  rw [principalAbsTotal_eq]
  apply Finset.sum_nonneg
  intro d _
  change 0≤|(ArithmeticFunction.moebius d:ℝ)| *(d:ℝ)^a/(d.totient:ℝ)*principalAbsInner a d
  have h : 0≤principalAbsInner a d := by
    rw [principalAbsInner_eq]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  positivity

private theorem principalAbsTotal_power_bound {a : ℝ} (ha : a≤1) {q : ℕ} (hq : q≠0) :
    principalAbsTotal a q≤(4:ℝ)^q.primeFactors.card := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hq rfl).elim
  | one => simp [(principalAbsTotal_mult a).map_one]
  | prime_pow p m hp hm =>
    rw [Nat.primeFactors_prime_pow hm.ne' hp,card_singleton,pow_one]
    exact principalAbsTotal_prime_pow ha hp m hm
  | coprime q r hq₁ hr₁ hc IHq IHr =>
    have hq₀ : q≠0 := by omega
    have hr₀ : r≠0 := by omega
    rw [(principalAbsTotal_mult a).map_mul_of_coprime hc,Nat.primeFactors_mul hq₀ hr₀,
      card_union_of_disjoint hc.disjoint_primeFactors,pow_add]
    exact mul_le_mul (IHq hq₀) (IHr hr₀) (principalAbsTotal_nonneg _ _) (by positivity)

/-- The exact sum of absolute principal Möbius term weights, with
the actual divisor power retained. -/
def smoothMajorPrincipalAbsoluteMass (q : ℕ) (a : ℝ) : ℝ :=
  ∑ d ∈ q.divisors, (|(ArithmeticFunction.moebius (q/d):ℝ)|/((q/d).totient:ℝ))*
    ∑ e ∈ (q/d).divisors, |(ArithmeticFunction.moebius e:ℝ)| *((d*e:ℕ):ℝ)^(-a)

private theorem principalAbsMass_real (q : ℕ) (hq : q≠0) (a : ℝ) :
    smoothMajorPrincipalAbsoluteMass q a=(q:ℝ)^(-a)*principalAbsTotal a q := by
  unfold smoothMajorPrincipalAbsoluteMass
  rw [principalAbsTotal_eq,← Nat.sum_div_divisors q (principalAbsStratum a),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  let m := q/d
  have hdm : d*m=q := by simpa [m,mul_comm] using Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hd₀ : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hm₀ : (0:ℝ)<m := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd))
  have hD : (d:ℝ)^(-a)=(q:ℝ)^(-a)*(m:ℝ)^a := by
    rw [← hdm,Nat.cast_mul,Real.mul_rpow hd₀.le hm₀.le,mul_assoc,
      ← rpow_add hm₀,neg_add_cancel,rpow_zero,mul_one]
  simp_rw [Nat.cast_mul,Real.mul_rpow hd₀.le (Nat.cast_nonneg _)]
  simp_rw [show ∀ (e : ℕ), |(ArithmeticFunction.moebius e:ℝ)| *((d:ℝ)^(-a)*(e:ℝ)^(-a))=
    (d:ℝ)^(-a)*(|(ArithmeticFunction.moebius e:ℝ)| *(e:ℝ)^(-a)) by intro e; ring]
  rw [← Finset.mul_sum,← principalAbsInner_eq a m]
  change _ = (q:ℝ)^(-a)*
    (|(ArithmeticFunction.moebius m:ℝ)| *(m:ℝ)^a/(m.totient:ℝ)*principalAbsInner a m)
  rw [hD]
  ring

/-- The genuine absolute divisor mass obeys the source
q^(-α+ε) envelope. No divisor-count asymptotic is assumed. -/
theorem smoothMajorPrincipalAbsoluteMass_le {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) (_hq : q≠0) (a : ℝ), a≤1 →
      smoothMajorPrincipalAbsoluteMass q a≤C*(q:ℝ)^(-a+ε) := by
  obtain ⟨C,hC,h⟩ := eight_pow_primeFactors_le hε
  refine ⟨C,hC,?_⟩
  intro q hq a ha
  have hq₀ : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
  rw [principalAbsMass_real q hq a]
  calc
    _ ≤ (q:ℝ)^(-a)*(4:ℝ)^q.primeFactors.card :=
      mul_le_mul_of_nonneg_left (principalAbsTotal_power_bound ha hq) (rpow_nonneg hq₀.le _)
    _ ≤ (q:ℝ)^(-a)*(8:ℝ)^q.primeFactors.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (rpow_nonneg hq₀.le _)
    _ ≤ (q:ℝ)^(-a)*(C*(q:ℝ)^ε) := mul_le_mul_of_nonneg_left (h q hq) (rpow_nonneg hq₀.le _)
    _ = _ := by rw [mul_left_comm,← rpow_add hq₀]

end
end Patience.Sharp
