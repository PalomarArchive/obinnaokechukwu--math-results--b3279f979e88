module
public import Patience.ButsonMajorMoebiusLocal
public import Patience.ButsonModulusConductor
public import Mathlib.Data.Nat.Factorization.Induction

/-! # All-modulus Lemma A.1 and the actual coefficient in (2.4)

The divisor expansion factors by ordinary coprime CRT, exactly as the
published proof. Regrouping by gcd strata gives the doubly indexed
formula (2.4), with the true weighted local wave as its value. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

theorem smoothMajorDivisorMass_mul {q r : ℕ} (hq : q≠0) (hr : r≠0) (α y : ℝ) :
    smoothMajorDivisorMass α y (q*r) =
      smoothMajorDivisorMass α y q * smoothMajorDivisorMass α y r := by
  classical
  unfold smoothMajorDivisorMass
  simp only [Nat.primeFactors_mul hq hr]
  have hh : (∀ p ∈ q.primeFactors ∪ r.primeFactors, (p:ℝ)≤y) ↔
      (∀ p ∈ q.primeFactors, (p:ℝ)≤y) ∧ (∀ p ∈ r.primeFactors, (p:ℝ)≤y) := by
    simp [Finset.mem_union,or_imp,forall_and]
  simp only [hh]
  by_cases hq' : ∀ p ∈ q.primeFactors, (p:ℝ)≤y <;>
    by_cases hr' : ∀ p ∈ r.primeFactors, (p:ℝ)≤y <;>
    simp_all [Nat.cast_mul,Real.mul_rpow (by positivity : (0:ℝ)≤q) (by positivity : (0:ℝ)≤r)]
  obtain ⟨p,hp,hpq,hpy⟩ := hq'
  have hd : ¬∀ p : ℕ, p.Prime → p∣q → (p:ℝ)≤y := fun h => (not_le_of_gt hpy) (h p hp hpq)
  simp [hd]

private theorem divisors_product {q r : ℕ} (hq : q≠0) (hr : r≠0) (hc : q.Coprime r) :
    (q*r).divisors = (q.divisors ×ˢ r.divisors).image (fun t => t.1*t.2) := by
  ext d
  simp only [Finset.mem_image,Finset.mem_product,Nat.mem_divisors]
  constructor
  · intro hd
    refine ⟨(d.gcd q,d.gcd r),⟨⟨Nat.gcd_dvd_right _ _,hq⟩,⟨Nat.gcd_dvd_right _ _,hr⟩⟩,?_⟩
    rw [← hc.gcd_mul d,Nat.gcd_eq_left hd.1]
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact ⟨Nat.mul_dvd_mul hu.1 hv.1,mul_ne_zero hq hr⟩

private theorem divisors_product_injOn {q r : ℕ} (hc : q.Coprime r) :
    Set.InjOn (fun t : ℕ×ℕ => t.1*t.2) (↑(q.divisors ×ˢ r.divisors) : Set (ℕ×ℕ)) := by
  rintro ⟨u,v⟩ hUV ⟨u',v'⟩ hUV' he
  have hu := (Nat.mem_divisors.mp (mem_product.mp hUV).1).1
  have hv := (Nat.mem_divisors.mp (mem_product.mp hUV).2).1
  have hu' := (Nat.mem_divisors.mp (mem_product.mp hUV').1).1
  have hv' := (Nat.mem_divisors.mp (mem_product.mp hUV').2).1
  have hq1 : Nat.gcd (u*v) q = u := by
    rw [Nat.Coprime.gcd_mul_right_cancel _ (hc.symm.of_dvd_left hv),Nat.gcd_eq_left hu]
  have hq2 : Nat.gcd (u'*v') q = u' := by
    rw [Nat.Coprime.gcd_mul_right_cancel _ (hc.symm.of_dvd_left hv'),Nat.gcd_eq_left hu']
  have hr1 : Nat.gcd (u*v) r = v := by
    rw [Nat.Coprime.gcd_mul_left_cancel _ (hc.of_dvd_left hu),Nat.gcd_eq_left hv]
  have hr2 : Nat.gcd (u'*v') r = v' := by
    rw [Nat.Coprime.gcd_mul_left_cancel _ (hc.of_dvd_left hu'),Nat.gcd_eq_left hv']
  exact Prod.ext (hq1 ▸ hq2 ▸ congrArg (fun z : ℕ => z.gcd q) he)
    (hr1 ▸ hr2 ▸ congrArg (fun z : ℕ => z.gcd r) he)

private theorem majorMoebiusSum_mul {q r d e : ℕ} (hq : q≠0) (hr : r≠0)
    (hc : q.Coprime r) (hd : d∣q) (he : e∣r) (α y : ℝ) :
    (∑ u ∈ ((q*r)/(d*e)).divisors,
        (ArithmeticFunction.moebius u:ℝ) * smoothMajorDivisorMass α y (d*e*u)) =
      (∑ u ∈ (q/d).divisors,
        (ArithmeticFunction.moebius u:ℝ) * smoothMajorDivisorMass α y (d*u)) *
      (∑ u ∈ (r/e).divisors,
        (ArithmeticFunction.moebius u:ℝ) * smoothMajorDivisorMass α y (e*u)) := by
  have hqd : q/d≠0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq hd))).ne'
  have hre : r/e≠0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) he)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hr he))).ne'
  have hcr := hc.of_dvd (Nat.div_dvd_of_dvd hd) (Nat.div_dvd_of_dvd he)
  rw [Nat.mul_div_mul_comm hd he,divisors_product hqd hre hcr,Finset.sum_image (divisors_product_injOn hcr),
    Finset.sum_product,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have hu' := (Nat.mem_divisors.mp hu).1
  have hv' := (Nat.mem_divisors.mp hv).1
  have huv := hcr.of_dvd hu' hv'
  have hau : d*u≠0 := mul_ne_zero (ne_zero_of_dvd_ne_zero hq hd) (ne_zero_of_dvd_ne_zero hqd hu')
  have hav : e*v≠0 := mul_ne_zero (ne_zero_of_dvd_ne_zero hr he) (ne_zero_of_dvd_ne_zero hre hv')
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime huv,Int.cast_mul,
    show d*e*(u*v)=(d*u)*(e*v) by ring,smoothMajorDivisorMass_mul hau hav]
  ring

theorem smoothMajorMoebiusWeight_mul {q r d e : ℕ} (hq : q≠0) (hr : r≠0)
    (hc : q.Coprime r) (hd : d∣q) (he : e∣r) (α y : ℝ) :
    smoothMajorMoebiusWeight (q*r) (d*e) α y =
      smoothMajorMoebiusWeight q d α y * smoothMajorMoebiusWeight r e α y := by
  unfold smoothMajorMoebiusWeight
  rw [majorMoebiusSum_mul hq hr hc hd he,Nat.mul_div_mul_comm hd he,
    Nat.totient_mul (hc.of_dvd (Nat.div_dvd_of_dvd hd) (Nat.div_dvd_of_dvd he)),Nat.cast_mul,mul_inv_rev]
  ring

private theorem gcd_CRT_fst {q r : ℕ} (hc : q.Coprime r) [NeZero (q*r)] (b : ZMod (q*r)) :
    Nat.gcd (ZMod.chineseRemainder hc b).1.val q = Nat.gcd b.val q := by
  rw [smoothCRT_fst_val hc,ZMod.val_natCast,← Nat.gcd_rec q b.val,Nat.gcd_comm q b.val]

private theorem gcd_CRT_snd {q r : ℕ} (hc : q.Coprime r) [NeZero (q*r)] (b : ZMod (q*r)) :
    Nat.gcd (ZMod.chineseRemainder hc b).2.val r = Nat.gcd b.val r := by
  rw [smoothCRT_snd_val hc,ZMod.val_natCast,← Nat.gcd_rec r b.val,Nat.gcd_comm r b.val]

/-- The full pointwise Möbius equality of Appendix Lemma A.1. -/
theorem smoothMajorMoebiusWeight_eq_actual (q : ℕ) (hq : q≠0) (α y : ℝ) (b : ZMod q) :
    smoothMajorMoebiusWeight q (Nat.gcd b.val q) α y = smoothModulusWeight q α y b := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p m hp hm =>
    rw [smoothMajorMoebiusWeight_prime_pow hp,smoothModulusWeight_prime_pow hp]
  | zero => exact (hq rfl).elim
  | one => simp [smoothMajorMoebiusWeight,smoothModulusWeight_one,smoothMajorDivisorMass]
  | coprime q r hq1 hr1 hc IHq IHr =>
    have hq' : q≠0 := by omega
    have hr' : r≠0 := by omega
    let _ : NeZero q := ⟨hq'⟩
    let _ : NeZero r := ⟨hr'⟩
    let _ : NeZero (q*r) := ⟨hq⟩
    rw [hc.gcd_mul b.val,smoothMajorMoebiusWeight_mul hq' hr' hc
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),smoothModulusWeight_mul hc]
    rw [← gcd_CRT_fst hc b,← gcd_CRT_snd hc b,IHq hq',IHr hr']

/-- The literal Eq. (2.4) coefficient with gcd strata and friable mass.
The inner divisor r ranges over (q/d).divisors, i.e. d*r divides q. -/
def smoothMajorSourceCoefficient (q : ℕ) [NeZero q] (α y : ℝ) (a : ZMod q) : ℂ :=
  ∑ d ∈ q.divisors, ∑ r ∈ (q/d).divisors,
    (((Nat.totient (q/d) : ℝ)⁻¹ * ((ArithmeticFunction.moebius r:ℝ) *
      smoothMajorDivisorMass α y (d*r)) : ℝ) : ℂ) *
    ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter (fun b => Nat.gcd b.val q = d),
      ZMod.stdAddChar (a*b)

/-- The source H coefficient equals the actual weighted Fourier wave. -/
theorem smoothMajorSourceCoefficient_eq_wave (q : ℕ) [NeZero q]
    (α y : ℝ) (a : ZMod q) :
    smoothMajorSourceCoefficient q α y a = smoothModulusWave q α y a := by
  classical
  unfold smoothMajorSourceCoefficient smoothModulusWave
  have hd (d : ℕ) :
      (∑ r ∈ (q/d).divisors,
        (((Nat.totient (q/d) : ℝ)⁻¹ * ((ArithmeticFunction.moebius r:ℝ) *
          smoothMajorDivisorMass α y (d*r)) : ℝ) : ℂ)) =
      (smoothMajorMoebiusWeight q d α y : ℂ) := by
    rw [smoothMajorMoebiusWeight,Finset.mul_sum,Complex.ofReal_sum]
  simp_rw [← Finset.sum_mul,hd,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  have hg : Nat.gcd b.val q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne q⟩
  rw [ite_eq_left hg,smoothMajorMoebiusWeight_eq_actual q (NeZero.ne q)]

end
end Patience.Sharp
