module
public import Patience.ButsonMajorPrincipalGcdGauss
public import Patience.ButsonLocalWaveBound

/-! # The principal primitive Gauss sums in degree one -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- For a primitive residue, the true modulus wave at cutoff zero
is exactly μ(q)/φ(q), including modulus one. -/
theorem smoothModulusWave_zero_cutoff_primitive (q : ℕ) [nz : NeZero q]
    (α : ℝ) (a : ZMod q) (ha : IsUnit a) :
    smoothModulusWave q α 0 a=(ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) := by
  revert a ha nz
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p m hp hm =>
    intro nz a hu
    have hprim : ¬p∣a.val := by
      have h : a.val.Coprime (p^m) := by
        rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
        exact hu
      exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_right_iff hm a.val p).mp h).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [smoothModulusWave_prime_pow hp,localSmoothWave_primitive_large hp j α
      (by exact_mod_cast hp.pos) a hprim]
    by_cases hj : j=0
    · subst j
      simp only [ite_true,show (0:ℕ).succ=1 by rfl,pow_one,
        ArithmeticFunction.moebius_apply_prime hp,Int.cast_neg,Int.cast_one,Nat.totient_prime hp]
      push_cast [hp.one_lt.le]
      rw [div_eq_mul_inv,neg_mul,one_mul]
    · rw [ite_eq_right hj,ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [hj]
  | zero => intro nz; exact (NeZero.ne 0 rfl).elim
  | one =>
    intro nz a _
    classical
    have hz (b : ZMod 1) : b=0 := Subsingleton.elim _ _
    simp [smoothModulusWave,smoothModulusWeight_one,hz]
  | coprime q r hq hr hc IHq IHr =>
    intro nz a hu
    let _ : NeZero q := ⟨by omega⟩
    let _ : NeZero r := ⟨by omega⟩
    obtain ⟨⟨b,c⟩,rfl⟩ := (smoothFrequencyCRT hc).surjective a
    obtain ⟨hb,hc'⟩ := (smoothFrequencyCRT_isUnit hc b c).mp hu
    rw [smoothModulusWave_mul hc,IHq b hb,IHr c hc',
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc,
      Int.cast_mul,Nat.cast_mul]
    ring

/-- Literal principal Gauss sum evaluation in the normalization
actually used in the source divisor splitting. -/
theorem smoothDirichletGauss_principal_primitive (q a : ℕ) [NeZero q]
    (ha : IsUnit (a:ZMod q)) :
    (q.totient:ℂ)⁻¹*smoothDirichletGauss q (a:ZMod q) 1=
      (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) := by
  rw [← smoothModulusWave_zero_cutoff_gauss q a 1]
  exact smoothModulusWave_zero_cutoff_primitive q 1 (a:ZMod q) ha

end
end Patience.Sharp
