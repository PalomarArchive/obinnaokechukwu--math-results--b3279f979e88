module
public import Patience.ButsonModulusConductor
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Data.Nat.Factorization.Induction

/-! # Full finite A.3 at every positive modulus

The linear congruence determines the last summand, so its literal
weighted count is expressed as a double sum. Ordinary CRT preserves
that congruence. Coprime multiplicativity and the checked prime-power
identity assemble the divisor sum. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

def smoothModulusDensity (q N : ℕ) (α y : ℝ) : ℝ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    (q:ℝ) * ∑ a : ZMod q, ∑ b : ZMod q,
      smoothModulusWeight q α y a * smoothModulusWeight q α y b *
        smoothModulusWeight q α y ((N:ZMod q)-(a+b))

/-- Literal weighted ternary congruence count q M(q) in which every
residue is summed, as in the statement of A.3. -/
theorem smoothModulusDensity_triples (q N : ℕ) [NeZero q] (α y : ℝ) :
    smoothModulusDensity q N α y =
      (q:ℝ) * ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q,
        if a+b+c=(N : ZMod q) then
          smoothModulusWeight q α y a * smoothModulusWeight q α y b *
            smoothModulusWeight q α y c
        else 0 := by
  classical
  rw [smoothModulusDensity,dite_eq_right (NeZero.ne q)]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have he (c : ZMod q) : a+b+c=(N:ZMod q) ↔ c=(N:ZMod q)-(a+b) := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [he,sum_ite_eq',mem_univ,ite_true]

theorem smoothModulusDensity_prime_pow {p : ℕ} (hp : p.Prime) (m N : ℕ) (α y : ℝ) :
    smoothModulusDensity (p^m) N α y = localSmoothDensity p m N hp α y := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [localSmoothDensity_pairs,smoothModulusDensity,dite_eq_right (pow_ne_zero _ hp.ne_zero)]
  simp only [smoothModulusWeight_prime_pow hp,Nat.cast_pow]

private theorem modulusDoubleSum_prod {q r : ℕ} [NeZero q] [NeZero r]
    (f : ZMod q → ZMod q → ℝ) (g : ZMod r → ZMod r → ℝ) :
    (∑ a : ZMod q × ZMod r, ∑ b : ZMod q × ZMod r, f a.1 b.1 * g a.2 b.2) =
      (∑ a : ZMod q, ∑ b : ZMod q, f a b) * (∑ a : ZMod r, ∑ b : ZMod r, g a b) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.mul_sum]

theorem smoothModulusDensity_mul {q r : ℕ} (h : q.Coprime r) (N : ℕ) (α y : ℝ) :
    smoothModulusDensity (q*r) N α y =
      smoothModulusDensity q N α y * smoothModulusDensity r N α y := by
  by_cases hq : q=0
  · simp [smoothModulusDensity,hq]
  by_cases hr : r=0
  · simp [smoothModulusDensity,hr]
  let _ : NeZero q := ⟨hq⟩
  let _ : NeZero r := ⟨hr⟩
  let _ : NeZero (q*r) := ⟨mul_ne_zero hq hr⟩
  simp only [smoothModulusDensity,dite_eq_right hq,dite_eq_right hr,
    dite_eq_right (mul_ne_zero hq hr),Nat.cast_mul]
  let cr := (ZMod.chineseRemainder h)
  let f (a b : ZMod (q*r)) := smoothModulusWeight (q*r) α y a *
    smoothModulusWeight (q*r) α y b * smoothModulusWeight (q*r) α y ((N:ZMod (q*r))-(a+b))
  let fq (a b : ZMod q) := smoothModulusWeight q α y a *
    smoothModulusWeight q α y b * smoothModulusWeight q α y ((N:ZMod q)-(a+b))
  let fr (a b : ZMod r) := smoothModulusWeight r α y a *
    smoothModulusWeight r α y b * smoothModulusWeight r α y ((N:ZMod r)-(a+b))
  change (q:ℝ)*(r:ℝ)*(∑ a, ∑ b, f a b) = ((q:ℝ)*(∑ a, ∑ b, fq a b)) * ((r:ℝ)*(∑ a, ∑ b, fr a b))
  have hpair (a b : ZMod (q*r)) : f a b = fq (cr a).1 (cr b).1 * fr (cr a).2 (cr b).2 := by
    unfold f fq fr
    simp only [smoothModulusWeight_mul h]
    change _ * _ * (smoothModulusWeight q α y (cr (_ - _)).1 *
      smoothModulusWeight r α y (cr (_ - _)).2) = _
    rw [map_sub,map_natCast,map_add]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.fst_natCast,Prod.snd_natCast]
    ring
  simp_rw [hpair]
  let G (a b : ZMod q × ZMod r) := fq a.1 b.1 * fr a.2 b.2
  change (q:ℝ)*(r:ℝ)*(∑ a, ∑ b, G (cr a) (cr b)) = _
  have hchange (a : ZMod (q*r)) : (∑ b, G (cr a) (cr b)) = ∑ b, G (cr a) b :=
    cr.toEquiv.sum_comp (G (cr a))
  simp_rw [hchange]
  have houter : (∑ a, ∑ b, G (cr a) b) = ∑ a, ∑ b, G a b :=
    cr.toEquiv.sum_comp (fun u => ∑ b, G u b)
  rw [houter,show (∑ a, ∑ b, G a b) = _ from modulusDoubleSum_prod fq fr]
  ring

private def smoothConductorArithmetic (N : ℕ) (α y : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun q => smoothModulusConductor q N α y,by simp [smoothModulusConductor]⟩

private def smoothDensityArithmetic (N : ℕ) (α y : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun q => (smoothModulusDensity q N α y : ℂ),by simp [smoothModulusDensity]⟩

open scoped ArithmeticFunction.zeta in
/-- Lemma A.3, over the actual complete set of divisors of a modulus. -/
theorem smoothModulusDensity_conductor_divisors (q N : ℕ) (α y : ℝ) :
    (smoothModulusDensity q N α y : ℂ) =
      ∑ d ∈ q.divisors, smoothModulusConductor d N α y := by
  let f := smoothDensityArithmetic N α y
  let g := smoothConductorArithmetic N α y
  have hf : f.IsMultiplicative := by
    constructor
    · have hw := smoothModulusDensity_prime_pow Nat.prime_two 0 N α y
      rw [localSmoothDensity_modulus_one Nat.prime_two] at hw
      change (smoothModulusDensity 1 N α y : ℂ) = 1
      rw [show smoothModulusDensity 1 N α y = 1 by simpa only [pow_zero] using hw,Complex.ofReal_one]
    · intro q r h
      change (smoothModulusDensity (q*r) N α y : ℂ) = _ * _
      rw [smoothModulusDensity_mul h,Complex.ofReal_mul]
      rfl
  have hg : g.IsMultiplicative := ⟨smoothModulusConductor_one N α y,
      fun hc => smoothModulusConductor_mul hc N α y⟩
  let gz := g * (ζ : ArithmeticFunction ℂ)
  have hgz : gz.IsMultiplicative := hg.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have he : f=gz := (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf gz hgz).2 (by
    intro p m hp
    unfold gz
    rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.divisors_prime_pow hp,Finset.sum_map]
    change (smoothModulusDensity (p^m) N α y : ℂ) =
      ∑ j ∈ Finset.range (m+1), smoothModulusConductor (p^j) N α y
    rw [smoothModulusDensity_prime_pow hp,localSmoothDensity_conductor_sum hp]
    simp_rw [smoothModulusConductor_prime_pow hp])
  change f q = _
  rw [he,show gz q = _ from ArithmeticFunction.coe_mul_zeta_apply]
  rfl


end
end Patience.Sharp
